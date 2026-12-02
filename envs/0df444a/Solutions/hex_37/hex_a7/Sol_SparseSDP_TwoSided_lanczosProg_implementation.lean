-- Prove2me | solution 1 for SparseSDP.TwoSided.lanczosProg_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:26:35.352744+00:00
-- url     : https://prove2.me/submissions/68cba71b-9c77-46ae-b89d-d057ded5e259

import Definitions.hex_42.hex_5d.Def_SparseSDP_TwoSided_lanczosProg
import Definitions.hex_65.hex_b4.Def_SparseSDP_TwoSided_sphereLaw
open Matrix
namespace SparseSDP.TwoSided
lemma exec_bind {α β : Type} (p : Prog α) (f : α → Prog β) (tape : Tape) (cur cnt : ℕ) :
    (p >>= f).exec tape cur cnt =
      let out := p.exec tape cur cnt
      (f out.1.1).exec tape out.1.2 out.2 := rfl

lemma exec_pure {α : Type} (v : α) (tape : Tape) (cur cnt : ℕ) :
    (pure v : Prog α).exec tape cur cnt = ((v,cur),cnt) := rfl

lemma exec_op {α : Type} (k : ℕ) (v : α) (tape : Tape) (cur cnt : ℕ) :
    (op k v).exec tape cur cnt = ((v,cur),cnt+k) := rfl

lemma exec_tick (k : ℕ) (tape : Tape) (cur cnt : ℕ) :
    (tick k).exec tape cur cnt = (((),cur),cnt+k) := rfl
end SparseSDP.TwoSided


open Matrix
namespace SparseSDP.TwoSided
/-- A program with a fixed value and no random-tape consumption. -/
def ExecDet {α : Type} (p : Prog α) (v : α) : Prop :=
  ∀ tape cur cnt, (p.exec tape cur cnt).1=(v,cur)

lemma ExecDet.pure {α : Type} (v : α) : ExecDet (pure v) v := by
  intro tape cur cnt; rfl
lemma ExecDet.op {α : Type} (k : ℕ) (v : α) : ExecDet (op k v) v := by
  intro tape cur cnt; rfl
lemma ExecDet.tick (k : ℕ) : ExecDet (tick k) () := by
  intro tape cur cnt; rfl
lemma ExecDet.bind {α β : Type} {p : Prog α} {v : α} {q : α → Prog β} {w : β}
    (hp : ExecDet p v) (hq : ExecDet (q v) w) : ExecDet (p >>= q) w := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hp tape cur cnt
  have hr := hq tape cur (p.exec tape cur cnt).2
  simpa only [hh] using hr

lemma ExecDet.forIn {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (f : σ → α → σ) (hs : ∀ a st, ExecDet (step a st) (.yield (f st a))) (st : σ) :
    ExecDet (forIn xs st step) (xs.foldl f st) := by
  induction xs generalizing st with
  | nil => simpa using ExecDet.pure st
  | cons a xs ih =>
    rw [List.forIn_cons,List.foldl_cons]
    apply ExecDet.bind (hs a st)
    exact ih _

lemma foldl_update_apply {α β : Type} [DecidableEq α] (xs : List α) (g f : α → β) (j : α) :
    (xs.foldl (fun v i => Function.update v i (f i)) g) j=if j∈xs then f j else g j := by
  induction xs generalizing g with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : j∈xs
    · simp [h]
    · by_cases hij : j=i
      · subst j; simp
      · simp [h,hij,Function.update_of_ne hij]

lemma foldl_update_finRange {d : ℕ} (g f : Vec d) :
    (List.finRange d).foldl (fun v i => Function.update v i (f i)) g=f := by
  funext j
  rw [foldl_update_apply]
  simp
def foldStop {α σ : Type} (f : α → σ → ForInStep σ) : List α → σ → σ
  | [],st => st
  | a::xs,st => match f a st with | .done st' => st' | .yield st' => foldStop f xs st'

lemma ExecDet.forInStop {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (f : α → σ → ForInStep σ) (hs : ∀ a st, ExecDet (step a st) (f a st)) (st : σ) :
    ExecDet (ForIn.forIn xs st step) (foldStop f xs st) := by
  induction xs generalizing st with
  | nil => exact ExecDet.pure st
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply ExecDet.bind (hs a st)
    cases he : f a st with
    | done st' => simp only [foldStop,he]; exact ExecDet.pure _
    | yield st' => simp only [foldStop,he]; exact ih _

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
/-- An upper bound on the additional operation count, from every initial state. -/
def ExecCost {α : Type} (p : Prog α) (B : ℝ) : Prop :=
  ∀ tape cur cnt, ((p.exec tape cur cnt).2 : ℝ) ≤ cnt+B

lemma ExecCost.pure {α : Type} (v : α) : ExecCost (pure v) 0 := by
  intro tape cur cnt
  simp [exec_pure]
lemma ExecCost.op {α : Type} (k : ℕ) (v : α) : ExecCost (op k v) k := by
  intro tape cur cnt
  simp [exec_op]
lemma ExecCost.tick (k : ℕ) : ExecCost (tick k) k := by
  intro tape cur cnt
  simp [exec_tick]
lemma ExecCost.mono {α : Type} {p : Prog α} {A B : ℝ} (hp : ExecCost p A) (hab : A ≤ B) : ExecCost p B := by
  intro tape cur cnt
  linarith [hp tape cur cnt]
lemma ExecCost.bind {α β : Type} {p : Prog α} {q : α → Prog β} {A B : ℝ}
    (hp : ExecCost p A) (hq : ∀ v,ExecCost (q v) B) : ExecCost (p >>= q) (A+B) := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hq (p.exec tape cur cnt).1.1 tape (p.exec tape cur cnt).1.2 (p.exec tape cur cnt).2
  have hp' := hp tape cur cnt
  linarith

lemma ExecCost.forIn_const {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (C : ℝ) (hC : 0 ≤ C) (hs : ∀ a st,ExecCost (step a st) C) (st : σ) :
    ExecCost (ForIn.forIn xs st step) ((xs.length : ℝ)*C) := by
  intro tape cur cnt
  induction xs generalizing st cur cnt with
  | nil => simp [List.forIn_nil,exec_pure]
  | cons a xs ih =>
    rw [List.forIn_cons,exec_bind]
    generalize he : (step a st).exec tape cur cnt=out
    obtain ⟨⟨res,cur'⟩,cnt'⟩ := out
    have hh := hs a st tape cur cnt
    rw [he] at hh
    cases res with
    | done st' =>
      simp only [exec_pure,List.length_cons,Nat.cast_add,Nat.cast_one]
      dsimp only at hh
      have hp : 0 ≤ (xs.length : ℝ)*C := by positivity
      linarith
    | yield st' =>
      have hi := ih st' cur' cnt'
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      dsimp only at hh
      linarith
lemma ExecCost.bind_det {α β : Type} {p : Prog α} {q : α → Prog β} {v : α} {A B : ℝ}
    (hp : ExecCost p A) (hdet : ExecDet p v) (hq : ExecCost (q v) B) :
    ExecCost (p >>= q) (A+B) := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hdet tape cur cnt
  have hq' := hq tape cur (p.exec tape cur cnt).2
  simp only [hh]
  have hp' := hp tape cur cnt
  linarith

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
abbrev KrylovState (d : ℕ) := Vec d × Vec d × ℝ × List (Vec d) × List ℝ × List ℝ
noncomputable def lcPureStep {d : ℕ} (K : Mat d) (k j : ℕ) (st : KrylovState d) : ForInStep (KrylovState d) :=
  let w := (-st.2.2.1) • st.1+K *ᵥ st.2.1
  let a := st.2.1 ⬝ᵥ w
  let w' := (-a) • st.2.1+w
  let b := l2 w'
  let qs := st.2.2.2.1++[st.2.1]
  let als := st.2.2.2.2.1++[a]
  if b=0 then .done (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2)
  else if j+1<k then .yield (st.2.1,(1/b) • w',b,qs,als,st.2.2.2.2.2++[b])
  else .yield (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2)

noncomputable def lcProgStep {d : ℕ} (mv : Vec d → Prog (Vec d)) (k j : ℕ)
    (st : KrylovState d) : Prog (ForInStep (KrylovState d)) := do
  tick 1
  let Kq ← mv st.2.1
  let w ← axpy (-st.2.2.1) st.1 Kq
  let a ← dotp st.2.1 w
  let w' ← axpy (-a) st.2.1 w
  let b ← nrm w'
  tick 2
  let qs := st.2.2.2.1++[st.2.1]
  let als := st.2.2.2.2.1++[a]
  tick 1
  if b=0 then pure (.done (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2))
  else do
    tick 1
    if j+1<k then do
      tick 1
      let binv ← op 1 (1/b)
      let qNext ← scale binv w'
      pure (.yield (st.2.1,qNext,b,qs,als,st.2.2.2.2.2++[b]))
    else pure (.yield (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2))

lemma lcProgStep_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (k j : ℕ) (st : KrylovState d) :
    ExecDet (lcProgStep mv k j st) (lcPureStep K k j st) := by
  unfold lcProgStep
  apply ExecDet.bind (ExecDet.tick 1)
  apply ExecDet.bind (hmv _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.tick 2)
  apply ExecDet.bind (ExecDet.tick 1)
  unfold lcPureStep
  dsimp only
  split
  · rename_i hb
    try simp only [hb,↓reduceIte]
    exact ExecDet.pure _
  · rename_i hb
    try simp only [hb,↓reduceIte]
    apply ExecDet.bind (ExecDet.tick 1)
    split
    · rename_i hk
      try simp only [hk,↓reduceIte]
      apply ExecDet.bind (ExecDet.tick 1)
      apply ExecDet.bind (ExecDet.op _ _)
      apply ExecDet.bind (ExecDet.op _ _)
      exact ExecDet.pure _
    · rename_i hk
      try simp only [hk,↓reduceIte]
      exact ExecDet.pure _

noncomputable def lcCoreModel {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) : Krylov d :=
  let st := foldStop (lcPureStep K k) (List.range k) (0,sphereNormalize u,0,[],[],[])
  ⟨st.2.2.2.1,st.2.2.2.2.1,st.2.2.2.2.2⟩

lemma lanczosCore_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosCore mv u k) (lcCoreModel K u k) := by
  unfold lanczosCore
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  have hh := ExecDet.forInStop (List.range k) (lcProgStep mv k) (lcPureStep K k)
    (lcProgStep_det K mv hmv k) (0,sphereNormalize u,0,[],[],[])
  unfold lcProgStep at hh
  apply ExecDet.bind hh
  exact ExecDet.pure _
noncomputable def lcExpModel {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) : Vec d :=
  let kr := lcCoreModel K u k
  let cs := NormedSpace.exp (tridiag kr.α kr.β) *ᵥ (fun i => if i.val=0 then 1 else 0)
  l2 u • (kr.q.zip (List.ofFn cs)).foldl (fun y p => p.2 • p.1+y) 0

lemma lanczosProg_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosProg mv u k) (lcExpModel K u k) := by
  unfold lanczosProg
  apply ExecDet.bind (lanczosCore_det K mv hmv u k)
  apply ExecDet.bind (ExecDet.op _ _)
  have hh := ExecDet.forIn
    ((lcCoreModel K u k).q.zip (List.ofFn
      (NormedSpace.exp (tridiag (lcCoreModel K u k).α (lcCoreModel K u k).β) *ᵥ
        (fun i => if i.val=0 then 1 else 0))))
    (fun p y => do tick 1; let z ← axpy p.2 p.1 y; pure (.yield z))
    (fun y p => p.2 • p.1+y) (by
      intro p y
      apply ExecDet.bind (ExecDet.tick 1)
      apply ExecDet.bind (ExecDet.op _ _)
      exact ExecDet.pure _) 0
  apply ExecDet.bind hh
  apply ExecDet.bind (ExecDet.op _ _)
  exact ExecDet.op _ _

lemma lanczosProg_value {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosProg mv u k) (lanczosExp K u k) := by
  have hh := lanczosProg_det K (fun v => pure (K *ᵥ v)) (fun v => ExecDet.pure _) u k
  have he : lanczosExp K u k=lcExpModel K u k := by
    exact congrArg Prod.fst (hh (fun _ => (0,0)) 0 0)
  rw [he]
  exact lanczosProg_det K mv hmv u k

lemma foldStop_size {α σ : Type} (f : α → σ → ForInStep σ) (size : σ → ℕ)
    (hs : ∀ a st, match f a st with
      | .done st' => size st' ≤ size st+1
      | .yield st' => size st' ≤ size st+1) (xs : List α) (st : σ) :
    size (foldStop f xs st) ≤ size st+xs.length := by
  induction xs generalizing st with
  | nil => simp [foldStop]
  | cons a xs ih =>
    have hh := hs a st
    cases he : f a st with
    | done st' =>
      simp only [foldStop,he,List.length_cons]
      rw [he] at hh
      omega
    | yield st' =>
      simp only [foldStop,he,List.length_cons]
      rw [he] at hh
      have hi := ih st'
      omega

lemma lcCoreModel_lengths {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) :
    (lcCoreModel K u k).q.length ≤ k ∧ (lcCoreModel K u k).α.length ≤ k := by
  have hq := foldStop_size (lcPureStep K k) (fun st => st.2.2.2.1.length) (by
    intro j st
    unfold lcPureStep
    dsimp only
    split_ifs <;> simp only [List.length_append,List.length_singleton,Nat.le_refl]) (List.range k) (0,sphereNormalize u,0,[],[],[])
  have ha := foldStop_size (lcPureStep K k) (fun st => st.2.2.2.2.1.length) (by
    intro j st
    unfold lcPureStep
    dsimp only
    split_ifs <;> simp only [List.length_append,List.length_singleton,Nat.le_refl]) (List.range k) (0,sphereNormalize u,0,[],[],[])
  simpa [lcCoreModel] using And.intro hq ha

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma lcProgStep_cost {d : ℕ} (mv : Vec d → Prog (Vec d)) (TK : ℝ)
    (hmv : ∀ v, ExecCost (mv v) TK) (k j : ℕ) (st : KrylovState d) :
    ExecCost (lcProgStep mv k j st) (TK+5*d+8) := by
  intro tape cur cnt
  have hh := hmv st.2.1 tape cur (cnt+1)
  unfold lcProgStep axpy dotp nrm scale
  simp only [exec_bind,exec_tick,exec_op,exec_pure]
  split_ifs <;> simp_all only [exec_bind,exec_tick,exec_op,exec_pure,↓reduceIte]
  all_goals try split_ifs
  all_goals try simp_all only [exec_bind,exec_tick,exec_op,exec_pure,↓reduceIte]
  all_goals simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
  all_goals linarith [Nat.cast_nonneg (α := ℝ) d]

lemma lanczosCore_cost {d : ℕ} (mv : Vec d → Prog (Vec d)) (TK : ℝ) (hTK : 0 ≤ TK)
    (hmv : ∀ v, ExecCost (mv v) TK) (u : Vec d) (k : ℕ) :
    ExecCost (lanczosCore mv u k) (2*d+2+(k : ℝ)*(TK+5*d+8)) := by
  have hh := ExecCost.forIn_const (List.range k) (lcProgStep mv k) (TK+5*d+8)
    (by positivity) (lcProgStep_cost mv TK hmv k) (0,sphereNormalize u,0,[],[],[])
  simp only [List.length_range] at hh
  unfold lcProgStep at hh
  have hbody : ExecCost (lanczosCore mv u k)
      ((d+1 : ℕ)+ ((1 : ℝ)+(d+((k : ℝ)*(TK+5*d+8)+0)))) := by
    unfold lanczosCore
    apply ExecCost.bind (ExecCost.op _ _)
    intro nu
    have hop : ExecCost (op 1 (1/nu)) (1 : ℝ) := by simpa using ExecCost.op 1 (1/nu)
    apply ExecCost.bind hop
    intro inv
    apply ExecCost.bind (ExecCost.op _ _)
    intro q1
    have hh' := ExecCost.forIn_const (List.range k) (lcProgStep mv k) (TK+5*d+8)
      (by positivity) (lcProgStep_cost mv TK hmv k) (0,q1,0,[],[],[])
    simp only [List.length_range] at hh'
    unfold lcProgStep at hh'
    apply ExecCost.bind hh'
    intro st
    exact ExecCost.pure _
  apply hbody.mono
  push_cast
  ring_nf
  exact le_rfl
lemma lanczosProg_cost_raw {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d)) (TK : ℝ)
    (hTK : 0 ≤ TK) (hmv : ∀ v, ExecCost (mv v) TK)
    (hdet : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecCost (lanczosProg mv u k)
      (2*d+2+(k : ℝ)*(TK+5*d+8)+((k : ℝ)^2+((k : ℝ)*(1+(d+0))+((d+1 : ℕ)+(d : ℝ))))) := by
  obtain ⟨hq,ha⟩ := lcCoreModel_lengths K u k
  unfold lanczosProg
  apply ExecCost.bind_det (lanczosCore_cost mv TK hTK hmv u k) (lanczosCore_det K mv hdet u k)
  have hc : ((lcCoreModel K u k).α.length^2 : ℝ) ≤ (k : ℝ)^2 := by
    have hh : ((lcCoreModel K u k).α.length : ℝ) ≤ k := by exact_mod_cast ha
    nlinarith
  have hc' : (((lcCoreModel K u k).α.length^2 : ℕ) : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast hc
  apply ExecCost.bind ((ExecCost.op _ _).mono hc')
  intro cs
  have hs := ExecCost.forIn_const ((lcCoreModel K u k).q.zip (List.ofFn cs))
    (fun p y => do tick 1; let z ← axpy p.2 p.1 y; pure (.yield z))
    (1+(d+0) : ℝ) (by positivity) (by
      intro p y
      have htick : ExecCost (tick 1) (1 : ℝ) := by simpa using ExecCost.tick 1
      apply ExecCost.bind htick
      intro _
      apply ExecCost.bind (ExecCost.op d _)
      intro z
      exact ExecCost.pure _) 0
  have hlen : ((lcCoreModel K u k).q.zip (List.ofFn cs)).length ≤ k := by
    rw [List.length_zip]
    exact (Nat.min_le_left _ _).trans hq
  have hlen' : (((lcCoreModel K u k).q.zip (List.ofFn cs)).length : ℝ) ≤ k := by exact_mod_cast hlen
  apply ExecCost.bind (hs.mono (mul_le_mul_of_nonneg_right hlen' (by positivity)))
  intro y
  apply ExecCost.bind (ExecCost.op (d+1) _)
  intro nu
  exact ExecCost.op d _

lemma lanczosProg_cost {d : ℕ} (hd : 1 ≤ d) (K : Mat d) (mv : Vec d → Prog (Vec d)) (TK : ℝ)
    (hTK : 0 ≤ TK) (hmv : ∀ v, ExecCost (mv v) TK)
    (hdet : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) (hk : 1 ≤ k) :
    ExecCost (lanczosProg mv u k) (32*((k : ℝ)*(TK+d)+(k : ℝ)^2)) := by
  apply (lanczosProg_cost_raw K mv TK hTK hmv hdet u k).mono
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  nlinarith only [hTK,hd',hk',mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hTK,
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ (d : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hd' (show 0 ≤ (k : ℝ) by positivity)]

end SparseSDP.TwoSided
theorem solution {d : ℕ} (hd : 1 ≤ d)
    (K : SparseSDP.TwoSided.Mat d)
    (mv : SparseSDP.TwoSided.Vec d → SparseSDP.TwoSided.Prog (SparseSDP.TwoSided.Vec d))
    (TK : ℝ) (hTK : 0 ≤ TK) (hmv : SparseSDP.TwoSided.Implements mv K TK)
    (u : SparseSDP.TwoSided.Vec d) (q : ℕ) (hq : 1 ≤ q) :
    ∀ (tape : SparseSDP.TwoSided.Tape) (cur cnt : ℕ),
      ((SparseSDP.TwoSided.lanczosProg mv u q).exec tape cur cnt).1 =
        (SparseSDP.TwoSided.lanczosExp K u q,cur) ∧
      (((SparseSDP.TwoSided.lanczosProg mv u q).exec tape cur cnt).2 : ℝ) ≤
        cnt+32*((q : ℝ)*(TK+d)+(q : ℝ)^2)  := by
  have hv : ∀ v, SparseSDP.TwoSided.ExecDet (mv v) (K *ᵥ v) := by
    intro v tape cur cnt
    exact Prod.ext (hmv v tape cur cnt).1 (hmv v tape cur cnt).2.1
  have hc : ∀ v, SparseSDP.TwoSided.ExecCost (mv v) TK := by
    intro v tape cur cnt
    exact (hmv v tape cur cnt).2.2.2
  intro tape cur cnt
  exact ⟨SparseSDP.TwoSided.lanczosProg_value K mv hv u q tape cur cnt,
    SparseSDP.TwoSided.lanczosProg_cost hd K mv TK hTK hc hv u q hq tape cur cnt⟩
