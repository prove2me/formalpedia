-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.w_compile
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:59:15.81075+00:00
-- url     : https://prove2.me/submissions/ae06e18d-25d5-4dee-b295-5b826cdc0f35

import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode
import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
abbrev Sym := Option Bool
def At (T : Tape Sym) (G : ℤ → Sym) (h : ℤ) : Prop := ∀ i : ℤ, T.nth i = G (h + i)
lemma At.head {T : Tape Sym} {G : ℤ → Sym} {h : ℤ} (hT : At T G h) : T.head = G h := by
  have := hT 0; simpa using this
lemma At.right {T : Tape Sym} {G : ℤ → Sym} {h : ℤ} (hT : At T G h) :
    At (T.move Dir.right) G (h + 1) := by
  intro i; rw [Tape.move_right_nth, hT]; congr 1; ring
lemma At.left {T : Tape Sym} {G : ℤ → Sym} {h : ℤ} (hT : At T G h) :
    At (T.move Dir.left) G (h - 1) := by
  intro i; rw [Tape.move_left_nth, hT]; congr 1; ring
lemma At.write {T : Tape Sym} {G : ℤ → Sym} {h : ℤ} (hT : At T G h) (a : Sym) :
    At (T.write a) (Function.update G h a) h := by
  intro i
  rw [Tape.write_nth]
  by_cases hi : i = 0
  · subst hi; simp
  · rw [if_neg hi, hT, Function.update_of_ne]; omega
section Generic
variable {Λ : Type} [Inhabited Λ] (M : TM0.Machine Sym Λ)
inductive Steps : ℕ → TM0.Cfg Sym Λ → TM0.Cfg Sym Λ → Prop
  | refl (a) : Steps 0 a a
  | step {t a b c} : TM0.step M a = some b → Steps t b c → Steps (t + 1) a c
lemma Steps.trans {t s : ℕ} {a b c : TM0.Cfg Sym Λ} (h1 : Steps M t a b) (h2 : Steps M s b c) :
    Steps M (t + s) a c := by
  induction h1 with
  | refl => simpa using h2
  | step h _ ih => rw [Nat.add_right_comm]; exact Steps.step h (ih h2)
def Reach (q : Λ) (G : ℤ → Sym) (h : ℤ) (t : ℕ) (q' : Λ) (G' : ℤ → Sym) (h' : ℤ) : Prop :=
  ∀ T, At T G h → ∃ T', Steps M t ⟨q, T⟩ ⟨q', T'⟩ ∧ At T' G' h'
variable {M}
lemma Reach.zero (q : Λ) (G : ℤ → Sym) (h : ℤ) : Reach M q G h 0 q G h :=
  fun T hT => ⟨T, Steps.refl _, hT⟩
lemma Reach.trans {q q' q'' : Λ} {G G' G'' : ℤ → Sym} {h h' h'' : ℤ} {t s : ℕ}
    (h1 : Reach M q G h t q' G' h') (h2 : Reach M q' G' h' s q'' G'' h'') :
    Reach M q G h (t + s) q'' G'' h'' := by
  intro T hT
  obtain ⟨T1, s1, a1⟩ := h1 T hT
  obtain ⟨T2, s2, a2⟩ := h2 T1 a1
  exact ⟨T2, s1.trans M s2, a2⟩
lemma Reach.cast {q q' : Λ} {G G' : ℤ → Sym} {h h' : ℤ} {t s : ℕ}
    (h1 : Reach M q G h t q' G' h') (e : t = s) : Reach M q G h s q' G' h' := e ▸ h1
lemma Reach.congrG {q q' : Λ} {G G' G'' : ℤ → Sym} {h h' : ℤ} {t : ℕ}
    (h1 : Reach M q G h t q' G' h') (e : G' = G'') : Reach M q G h t q' G'' h' := e ▸ h1
lemma Reach.right {q q' : Λ} {G : ℤ → Sym} {h : ℤ} (hm : M q (G h) = some (q', .move .right)) :
    Reach M q G h 1 q' G (h + 1) := by
  intro T hT
  refine ⟨T.move Dir.right, Steps.step ?_ (Steps.refl _), hT.right⟩
  simp [TM0.step, hT.head, hm]
lemma Reach.left {q q' : Λ} {G : ℤ → Sym} {h : ℤ} (hm : M q (G h) = some (q', .move .left)) :
    Reach M q G h 1 q' G (h - 1) := by
  intro T hT
  refine ⟨T.move Dir.left, Steps.step ?_ (Steps.refl _), hT.left⟩
  simp [TM0.step, hT.head, hm]
lemma Reach.write {q q' : Λ} {G : ℤ → Sym} {h : ℤ} {a : Sym}
    (hm : M q (G h) = some (q', .write a)) :
    Reach M q G h 1 q' (Function.update G h a) h := by
  intro T hT
  refine ⟨T.write a, Steps.step ?_ (Steps.refl _), hT.write a⟩
  simp [TM0.step, hT.head, hm]
lemma Reach.runRight {q : Λ} (Pr : Sym → Prop)
    (hq : ∀ x, Pr x → M q x = some (q, .move .right)) {G : ℤ → Sym} :
    ∀ (m : ℕ) (h : ℤ), (∀ i : ℕ, i < m → Pr (G (h + i))) → Reach M q G h m q G (h + m) := by
  intro m
  induction m with
  | zero => intro h _; simpa using Reach.zero q G h
  | succ m ih =>
    intro h hP
    have h0 : Pr (G h) := by simpa using hP 0 (by omega)
    have h1 := Reach.right (M := M) (q := q) (G := G) (h := h) (hq _ h0)
    have h2 := ih (h + 1) (fun i hi => by
      have := hP (i + 1) (by omega); push_cast at this ⊢; rwa [add_assoc, add_comm 1 (i : ℤ)])
    have r := (h1.trans h2).cast (show 1 + m = m + 1 by omega)
    have e : h + 1 + (m : ℤ) = h + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at r; exact r
lemma Reach.runLeft {q : Λ} (Pr : Sym → Prop)
    (hq : ∀ x, Pr x → M q x = some (q, .move .left)) {G : ℤ → Sym} :
    ∀ (m : ℕ) (h : ℤ), (∀ i : ℕ, i < m → Pr (G (h - i))) → Reach M q G h m q G (h - m) := by
  intro m
  induction m with
  | zero => intro h _; simpa using Reach.zero q G h
  | succ m ih =>
    intro h hP
    have h0 : Pr (G h) := by simpa using hP 0 (by omega)
    have h1 := Reach.left (M := M) (q := q) (G := G) (h := h) (hq _ h0)
    have h2 := ih (h - 1) (fun i hi => by
      have := hP (i + 1) (by omega); push_cast at this ⊢; rwa [sub_sub, add_comm 1 (i : ℤ)])
    have r := (h1.trans h2).cast (show 1 + m = m + 1 by omega)
    have e : h - 1 - (m : ℤ) = h - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at r; exact r
lemma steps_iterate {t : ℕ} {a b : TM0.Cfg Sym Λ} (hs : Steps M t a b) :
    (fun s => (TM0.step M s).getD s)^[t] a = b := by
  induction hs with
  | refl => rfl
  | step h _ ih => simp [Function.iterate_succ_apply, h, ih]
end Generic
def Gs (rem : List Bool) (R : List Sym) (z : ℤ) : Sym :=
  if z < 0 then
    (if 0 ≤ (rem.length : ℤ) + z then (rem.map some).getD ((rem.length : ℤ) + z).toNat none
     else none)
  else if z = 0 then none else R.getD (z - 1).toNat none
def blk (v : ℕ) : List Sym := List.replicate v (some true) ++ [some false]
def creg (c : ℕ → ℕ) (K : ℕ) : List Sym := (List.range K).flatMap fun j => blk (c j)
lemma creg_succ (c : ℕ → ℕ) (K : ℕ) : creg c (K + 1) = creg c K ++ blk (c K) := by
  simp [creg, List.range_succ, List.flatMap_append]
lemma creg_length (c : ℕ → ℕ) (K : ℕ) : (creg c K).length = ∑ j ∈ Finset.range K, (c j + 1) := by
  induction K with
  | zero => simp [creg]
  | succ K ih => rw [creg_succ, List.length_append, ih, Finset.sum_range_succ]; simp [blk]
lemma creg_congr {c c' : ℕ → ℕ} {K : ℕ} (h : ∀ j < K, c j = c' j) : creg c K = creg c' K := by
  unfold creg
  apply List.flatMap_congr
  intro j hj; rw [h j (List.mem_range.1 hj)]
lemma creg_split (c : ℕ → ℕ) {K j : ℕ} (hj : j < K) :
    creg c K = creg c j ++ blk (c j) ++
      ((List.range (K - j - 1)).flatMap fun i => blk (c (j + 1 + i))) := by
  unfold creg
  have : List.range K = List.range j ++ [j] ++ (List.range (K - j - 1)).map (fun i => j + 1 + i) := by
    rw [List.range_eq_range', List.range_eq_range', List.range'_eq_map_range]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range]
      rcases lt_trichotomy i j with h | h | h
      · rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]; simp
      · subst h; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [this, List.flatMap_append, List.flatMap_append, List.flatMap_map]
  simp
lemma blk_noneFree (v : ℕ) : ∀ x ∈ blk v, x ≠ none := by
  intro x hx; simp [blk] at hx; rcases hx with ⟨_, rfl⟩ | rfl <;> simp
lemma creg_noneFree (c : ℕ → ℕ) (K : ℕ) : ∀ x ∈ creg c K, x ≠ none := by
  intro x hx; simp only [creg, List.mem_flatMap] at hx
  obtain ⟨j, _, hj⟩ := hx; exact blk_noneFree _ x hj
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
inductive Ins where
  | inc (j nx : ℕ)
  | dec (j nx : ℕ)
  | pop (j nx : ℕ)
  | test (j nz zr : ℕ)
  | halt
def wsize : WProg → ℕ
  | .inc _ => 1
  | .dec _ => 1
  | .pop _ => 1
  | .loop _ p => wsize p + 1
  | .seq p q => wsize p + wsize q
lemma wsize_pos (p : WProg) : 0 < wsize p := by
  induction p <;> simp [wsize]; omega
def instrAt : WProg → ℕ → ℕ → ℕ → Ins
  | .inc j, _, e, _ => .inc j e
  | .dec j, _, e, _ => .dec j e
  | .pop j, _, e, _ => .pop j e
  | .loop j p, a, e, i => if i = a then .test j (a + 1) e else instrAt p (a + 1) a i
  | .seq p q, a, e, i =>
      if i < a + wsize p then instrAt p a (a + wsize p) i else instrAt q (a + wsize p) e i
def maxVar : WProg → ℕ
  | .inc j => j + 1
  | .dec j => j + 1
  | .pop j => j + 1
  | .loop j p => max (j + 1) (maxVar p)
  | .seq p q => max (maxVar p) (maxVar q)
lemma maxVar_pos (p : WProg) : 0 < maxVar p := by
  induction p <;> simp [maxVar] <;> omega
def Ins.j : Ins → ℕ
  | .inc j _ => j
  | .dec j _ => j
  | .pop j _ => j
  | .test j _ _ => j
  | .halt => 0
def Ins.tgt : Ins → Bool → ℕ
  | .inc _ nx, _ => nx
  | .dec _ nx, _ => nx
  | .pop _ nx, _ => nx
  | .test _ nz zr, b => if b then nz else zr
  | .halt, _ => 0
inductive Rt where
  | I (tw : Bool)
  | D
  | T
  deriving DecidableEq, Fintype
inductive Mi (K : ℕ) where
  | ent
  | w (r : Rt) (k : Fin (K + 1))
  | ins (a : Sym) (tw : Bool)
  | mv (a : Sym) (tw : Bool)
  | rI (tw : Bool)
  | dRd
  | dW (a : Sym)
  | dR1
  | dR2
  | dL
  | rB (b : Bool)
  | rH
  | pL1
  | pL2
  | pRd
  | pS (b : Bool)
  | pR (b : Bool)
  | fR
  | acc
  | rej
  | sc
  | iw (k : Fin (K + 1))
  | im (k : Fin (K + 1))
  deriving DecidableEq, Fintype
section Machine
variable (p : WProg)
abbrev KK : ℕ := maxVar p
abbrev LL : ℕ := wsize p + 1
def code (i : ℕ) : Ins := if i < wsize p then instrAt p 0 (wsize p) i else .halt
def toL (t : ℕ) : Fin (LL p) := ⟨t % LL p, Nat.mod_lt _ (Nat.succ_pos _)⟩
def toK (t : ℕ) : Fin (KK p + 1) := ⟨t % (KK p + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
abbrev St := Fin (LL p) × Mi (KK p)
instance : Inhabited (St p) := ⟨(⟨0, Nat.succ_pos _⟩, Mi.sc)⟩
open Mi in
def tIns (l : Fin (LL p)) (a : Sym) (tw : Bool) (x : Sym) : Option (St p × TM0.Stmt Sym) :=
  some ((l, if x = none then rI tw else mv x tw), .write a)
open Mi in
def δ : St p → Sym → Option (St p × TM0.Stmt Sym)
  | (l, ent), _ =>
    match code p l with
    | .inc j _ => some ((l, w (.I false) (toK p j)), .move .right)
    | .dec j _ => some ((l, w .D (toK p j)), .move .right)
    | .test j _ _ => some ((l, w .T (toK p j)), .move .right)
    | .pop _ _ => some ((l, pL1), .move .left)
    | .halt => some ((l, fR), .move .right)
  | (l, w r k), x =>
    if (k : ℕ) = 0 then
      match r with
      | .I tw => tIns p l (some true) tw x
      | .D => match x with
        | some true => some ((l, dRd), .move .right)
        | some false => some ((l, rB true), .move .left)
        | none => none
      | .T => match x with
        | some true => some ((l, rB true), .move .left)
        | some false => some ((l, rB false), .move .left)
        | none => none
    else
      match x with
      | some true => some ((l, w r k), .move .right)
      | some false => some ((l, w r (toK p ((k : ℕ) - 1))), .move .right)
      | none => none
  | (l, ins a tw), x => tIns p l a tw x
  | (l, mv a tw), _ => some ((l, ins a tw), .move .right)
  | (l, rI tw), x =>
    match x with
    | none =>
      if tw then some ((l, w (.I false) (toK p (code p l).j)), .move .right)
      else some ((toL p ((code p l).tgt true), ent), .write none)
    | some _ => some ((l, rI tw), .move .left)
  | (l, dRd), x => some ((l, dW x), .move .left)
  | (l, dW a), _ => some ((l, if a = none then dL else dR1), .write a)
  | (l, dR1), _ => some ((l, dR2), .move .right)
  | (l, dR2), _ => some ((l, dRd), .move .right)
  | (l, dL), _ => some ((l, rB true), .move .left)
  | (l, rB b), x =>
    match x with
    | none => some ((toL p ((code p l).tgt b), ent), .write none)
    | some _ => some ((l, rB b), .move .left)
  | (l, rH), x =>
    match x with
    | none => some ((l, ent), .write none)
    | some _ => some ((l, rH), .move .left)
  | (l, pL1), x =>
    match x with
    | none => some ((toL p ((code p l).tgt true), ent), .move .right)
    | some _ => some ((l, pL2), .move .left)
  | (l, pL2), x =>
    match x with
    | none => some ((l, pRd), .move .right)
    | some _ => some ((l, pL2), .move .left)
  | (l, pRd), x =>
    match x with
    | some b => some ((l, pS b), .write none)
    | none => none
  | (l, pS b), _ => some ((l, pR b), .move .right)
  | (l, pR b), x =>
    match x with
    | none => some ((l, w (.I b) (toK p (code p l).j)), .move .right)
    | some _ => some ((l, pR b), .move .right)
  | (l, fR), x =>
    match x with
    | some true => some ((l, acc), .write x)
    | _ => some ((l, rej), .write x)
  | (_, acc), _ => none
  | (_, rej), _ => none
  | (l, sc), x =>
    match x with
    | none => some ((l, iw (toK p (KK p))), .move .right)
    | some _ => some ((l, sc), .move .right)
  | (l, iw k), _ => some ((l, im k), .write (some false))
  | (l, im k), _ =>
    if (k : ℕ) ≤ 1 then some ((l, rH), .move .left)
    else some ((l, iw (toK p ((k : ℕ) - 1))), .move .right)
def verd : St p → Bool
  | (_, Mi.acc) => true
  | _ => false
end Machine
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
section R
variable {Λ : Type} [Inhabited Λ] {M : TM0.Machine Sym Λ}
lemma Reach.congr {q q' : Λ} {G G' G2 : ℤ → Sym} {h h' h2 : ℤ} {t t2 : ℕ}
    (h1 : Reach M q G h t q' G' h') (et : t = t2) (eG : G' = G2) (eh : h' = h2) :
    Reach M q G h t2 q' G2 h2 := by
  subst et eG eh; exact h1
lemma Reach.congrS {q q' : Λ} {G G0 G' : ℤ → Sym} {h h0 h' : ℤ} {t : ℕ}
    (h1 : Reach M q G h t q' G' h') (eG : G = G0) (eh : h = h0) :
    Reach M q G0 h0 t q' G' h' := by
  subst eG eh; exact h1
lemma Reach.runLeftI {q : Λ} (Pr : Sym → Prop) (hq : ∀ x, Pr x → M q x = some (q, .move .left))
    {G : ℤ → Sym} (m : ℕ) (h : ℤ) (hP : ∀ y : ℤ, h - m < y → y ≤ h → Pr (G y)) :
    Reach M q G h m q G (h - m) :=
  Reach.runLeft Pr hq m h (fun i hi => hP _ (by omega) (by omega))
lemma Reach.runRightI {q : Λ} (Pr : Sym → Prop) (hq : ∀ x, Pr x → M q x = some (q, .move .right))
    {G : ℤ → Sym} (m : ℕ) (h : ℤ) (hP : ∀ y : ℤ, h ≤ y → y < h + m → Pr (G y)) :
    Reach M q G h m q G (h + m) :=
  Reach.runRight Pr hq m h (fun i hi => hP _ (by omega) (by omega))
end R
section D
variable (p : WProg) {l : Fin (LL p)}
open Mi
lemma toK_val {t : ℕ} (ht : t ≤ KK p) : (toK p t : ℕ) = t := Nat.mod_eq_of_lt (by omega)
lemma toL_val {t : ℕ} (ht : t ≤ wsize p) : (toL p t : ℕ) = t :=
  Nat.mod_eq_of_lt (show t < wsize p + 1 by omega)
lemma δ_ent_inc {j nx : ℕ} (hc : code p l = .inc j nx) (x : Sym) :
    δ p (l, ent) x = some ((l, w (.I false) (toK p j)), .move .right) := by simp [δ, hc]
lemma δ_ent_dec {j nx : ℕ} (hc : code p l = .dec j nx) (x : Sym) :
    δ p (l, ent) x = some ((l, w .D (toK p j)), .move .right) := by simp [δ, hc]
lemma δ_ent_test {j nz zr : ℕ} (hc : code p l = .test j nz zr) (x : Sym) :
    δ p (l, ent) x = some ((l, w .T (toK p j)), .move .right) := by simp [δ, hc]
lemma δ_ent_pop {j nx : ℕ} (hc : code p l = .pop j nx) (x : Sym) :
    δ p (l, ent) x = some ((l, pL1), .move .left) := by simp [δ, hc]
lemma δ_ent_halt (hc : code p l = .halt) (x : Sym) :
    δ p (l, ent) x = some ((l, fR), .move .right) := by simp [δ, hc]
lemma δ_w_true {r : Rt} {k : Fin (KK p + 1)} (hk : (k : ℕ) ≠ 0) :
    δ p (l, w r k) (some true) = some ((l, w r k), .move .right) := by simp [δ, hk]
lemma δ_w_false {r : Rt} {k : Fin (KK p + 1)} (hk : (k : ℕ) ≠ 0) :
    δ p (l, w r k) (some false) = some ((l, w r (toK p ((k : ℕ) - 1))), .move .right) := by
  simp [δ, hk]
lemma δ_w0_I {tw : Bool} {k : Fin (KK p + 1)} (hk : (k : ℕ) = 0) (x : Sym) :
    δ p (l, w (.I tw) k) x = tIns p l (some true) tw x := by simp [δ, hk]
lemma δ_w0_D_true {k : Fin (KK p + 1)} (hk : (k : ℕ) = 0) :
    δ p (l, w .D k) (some true) = some ((l, dRd), .move .right) := by simp [δ, hk]
lemma δ_w0_D_false {k : Fin (KK p + 1)} (hk : (k : ℕ) = 0) :
    δ p (l, w .D k) (some false) = some ((l, rB true), .move .left) := by simp [δ, hk]
lemma δ_w0_T {k : Fin (KK p + 1)} (hk : (k : ℕ) = 0) (b : Bool) :
    δ p (l, w .T k) (some b) = some ((l, rB b), .move .left) := by cases b <;> simp [δ, hk]
lemma tIns_none {a : Sym} {tw : Bool} : tIns p l a tw none = some ((l, rI tw), .write a) := by
  simp [tIns]
lemma tIns_some {a x : Sym} {tw : Bool} (hx : x ≠ none) :
    tIns p l a tw x = some ((l, mv x tw), .write a) := by simp [tIns, hx]
lemma δ_ins {a : Sym} {tw : Bool} (x : Sym) : δ p (l, ins a tw) x = tIns p l a tw x := by simp [δ]
lemma δ_mv {a : Sym} {tw : Bool} (x : Sym) :
    δ p (l, mv a tw) x = some ((l, ins a tw), .move .right) := by simp [δ]
lemma δ_rI_some {tw : Bool} {x : Sym} (hx : x ≠ none) :
    δ p (l, rI tw) x = some ((l, rI tw), .move .left) := by
  cases x with
  | none => exact absurd rfl hx
  | some b => simp [δ]
lemma δ_rI_true :
    δ p (l, rI true) none = some ((l, w (.I false) (toK p (code p l).j)), .move .right) := by
  simp [δ]
lemma δ_rI_false :
    δ p (l, rI false) none = some ((toL p ((code p l).tgt true), ent), .write none) := by simp [δ]
lemma δ_dRd (x : Sym) : δ p (l, dRd) x = some ((l, dW x), .move .left) := by simp [δ]
lemma δ_dW_none (y : Sym) : δ p (l, dW none) y = some ((l, dL), .write none) := by simp [δ]
lemma δ_dW_some {x : Sym} (hx : x ≠ none) (y : Sym) :
    δ p (l, dW x) y = some ((l, dR1), .write x) := by simp [δ, hx]
lemma δ_dR1 (y : Sym) : δ p (l, dR1) y = some ((l, dR2), .move .right) := by simp [δ]
lemma δ_dR2 (y : Sym) : δ p (l, dR2) y = some ((l, dRd), .move .right) := by simp [δ]
lemma δ_dL (y : Sym) : δ p (l, dL) y = some ((l, rB true), .move .left) := by simp [δ]
lemma δ_rB_some {b : Bool} {x : Sym} (hx : x ≠ none) :
    δ p (l, rB b) x = some ((l, rB b), .move .left) := by
  cases x with
  | none => exact absurd rfl hx
  | some b => simp [δ]
lemma δ_rB_none {b : Bool} :
    δ p (l, rB b) none = some ((toL p ((code p l).tgt b), ent), .write none) := by simp [δ]
lemma δ_rH_some {x : Sym} (hx : x ≠ none) : δ p (l, rH) x = some ((l, rH), .move .left) := by
  cases x with
  | none => exact absurd rfl hx
  | some b => simp [δ]
lemma δ_rH_none : δ p (l, rH) none = some ((l, ent), .write none) := by simp [δ]
lemma δ_pL1_none :
    δ p (l, pL1) none = some ((toL p ((code p l).tgt true), ent), .move .right) := by simp [δ]
lemma δ_pL1_some {x : Sym} (hx : x ≠ none) : δ p (l, pL1) x = some ((l, pL2), .move .left) := by
  cases x with
  | none => exact absurd rfl hx
  | some b => simp [δ]
lemma δ_pL2_some {x : Sym} (hx : x ≠ none) : δ p (l, pL2) x = some ((l, pL2), .move .left) := by
  cases x with
  | none => exact absurd rfl hx
  | some b => simp [δ]
lemma δ_pL2_none : δ p (l, pL2) none = some ((l, pRd), .move .right) := by simp [δ]
lemma δ_pRd (b : Bool) : δ p (l, pRd) (some b) = some ((l, pS b), .write none) := by simp [δ]
lemma δ_pS {b : Bool} (x : Sym) : δ p (l, pS b) x = some ((l, pR b), .move .right) := by simp [δ]
lemma δ_pR_some {b : Bool} {x : Sym} (hx : x ≠ none) :
    δ p (l, pR b) x = some ((l, pR b), .move .right) := by
  cases x with
  | none => exact absurd rfl hx
  | some b => simp [δ]
lemma δ_pR_none {b : Bool} :
    δ p (l, pR b) none = some ((l, w (.I b) (toK p (code p l).j)), .move .right) := by simp [δ]
lemma δ_fR (b : Bool) :
    δ p (l, fR) (some b) = some ((l, if b then acc else rej), .write (some b)) := by
  cases b <;> simp [δ]
lemma δ_acc (x : Sym) : δ p (l, acc) x = none := by simp [δ]
lemma δ_rej (x : Sym) : δ p (l, rej) x = none := by simp [δ]
lemma δ_sc_some {x : Sym} (hx : x ≠ none) : δ p (l, sc) x = some ((l, sc), .move .right) := by
  cases x with
  | none => exact absurd rfl hx
  | some b => simp [δ]
lemma δ_sc_none : δ p (l, sc) none = some ((l, iw (toK p (KK p))), .move .right) := by simp [δ]
lemma δ_iw {k : Fin (KK p + 1)} (x : Sym) :
    δ p (l, iw k) x = some ((l, im k), .write (some false)) := by simp [δ]
lemma δ_im_le {k : Fin (KK p + 1)} (hk : (k : ℕ) ≤ 1) (x : Sym) :
    δ p (l, im k) x = some ((l, rH), .move .left) := by simp [δ, hk]
lemma δ_im_gt {k : Fin (KK p + 1)} (hk : 1 < (k : ℕ)) (x : Sym) :
    δ p (l, im k) x = some ((l, iw (toK p ((k : ℕ) - 1))), .move .right) := by
  simp [δ, show ¬ (k : ℕ) ≤ 1 by omega]
end D
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
section G
variable {rem : List Bool} {R : List Sym}
lemma Gs_zero : Gs rem R 0 = none := by simp [Gs]
lemma Gs_pos {z : ℤ} (hz : 0 < z) : Gs rem R z = R.getD (z - 1).toNat none := by
  simp [Gs, not_lt.2 hz.le, hz.ne']
lemma Gs_none_of_gt {z : ℤ} (hz : (R.length : ℤ) < z) : Gs rem R z = none := by
  rw [Gs_pos (by omega)]; exact List.getD_eq_default _ _ (by omega)
lemma Gs_ne_none {z : ℤ} (h1 : 0 < z) (h2 : z ≤ R.length) (hR : ∀ x ∈ R, x ≠ none) :
    Gs rem R z ≠ none := by
  rw [Gs_pos h1, List.getD_eq_getElem _ _ (by omega)]; exact hR _ (List.getElem_mem _)
lemma Gs_nonpos {z : ℤ} (hz : z ≤ 0) (R' : List Sym) : Gs rem R z = Gs rem R' z := by
  simp only [Gs]; split_ifs <;> first | rfl | omega
lemma Gs_neg_ne {z : ℤ} (h1 : -(rem.length : ℤ) ≤ z) (h2 : z < 0) : Gs rem R z ≠ none := by
  simp only [Gs, if_pos h2, if_pos (show 0 ≤ (rem.length : ℤ) + z by omega)]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
lemma Gs_neg_none {z : ℤ} (h1 : z < -(rem.length : ℤ)) : Gs rem R z = none := by
  simp only [Gs, if_pos (show z < 0 by omega), if_neg (show ¬ 0 ≤ (rem.length : ℤ) + z by omega)]
lemma Gs_ins_low (A B : List Sym) (x : Sym) {y : ℤ} (hy : y ≤ A.length) :
    Gs rem (A ++ x :: B) y = Gs rem (A ++ B) y := by
  rcases le_or_gt y 0 with h | h
  · exact Gs_nonpos h _
  · rw [Gs_pos h, Gs_pos h, List.getD_append _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega)]
lemma Gs_ins_mid (A B : List Sym) (x : Sym) : Gs rem (A ++ x :: B) ((A.length : ℤ) + 1) = x := by
  rw [Gs_pos (by omega), List.getD_append_right _ _ _ _ (by omega)]
  have : ((A.length : ℤ) + 1 - 1).toNat - A.length = 0 := by omega
  rw [this]; rfl
lemma Gs_ins_high (A B : List Sym) (x : Sym) {y : ℤ} (hy : (A.length : ℤ) + 1 ≤ y) :
    Gs rem (A ++ x :: B) (y + 1) = Gs rem (A ++ B) y := by
  rw [Gs_pos (by omega), Gs_pos (by omega), List.getD_append_right _ _ _ _ (by omega),
    List.getD_append_right _ _ _ _ (by omega)]
  have : (y + 1 - 1).toNat - A.length = ((y - 1).toNat - A.length) + 1 := by omega
  rw [this, List.getD_cons_succ]
lemma Gs_pop_head (b : Bool) (r : List Bool) : Gs (b :: r) R (-((r.length : ℤ) + 1)) = some b := by
  simp only [Gs, List.length_cons]
  rw [if_pos (by omega), if_pos (by push_cast; omega)]
  have : ((((r.length + 1 : ℕ)) : ℤ) + -((r.length : ℤ) + 1)).toNat = 0 := by push_cast; omega
  rw [this]; rfl
lemma Gs_pop (b : Bool) (r : List Bool) :
    Function.update (Gs (b :: r) R) (-((r.length : ℤ) + 1)) none = Gs r R := by
  funext z
  by_cases hz : z = -((r.length : ℤ) + 1)
  · subst hz; rw [Function.update_self, Gs_neg_none (by omega)]
  · rw [Function.update_of_ne hz]
    by_cases h0 : z < 0
    · by_cases h1 : 0 ≤ (r.length : ℤ) + z
      · simp only [Gs, if_pos h0, List.length_cons, if_pos h1, if_pos (show 0 ≤ ((r.length + 1 : ℕ) : ℤ) + z by push_cast; omega)]
        have : (((r.length + 1 : ℕ) : ℤ) + z).toNat = ((r.length : ℤ) + z).toNat + 1 := by
          push_cast; omega
        rw [this, List.map_cons, List.getD_cons_succ]
      · rw [Gs_neg_none (by simp; omega), Gs_neg_none (by omega)]
    · simp only [Gs, if_neg h0]
lemma Gs_snoc (x : Sym) : Function.update (Gs rem R) ((R.length : ℤ) + 1) x = Gs rem (R ++ [x]) := by
  funext z
  by_cases hz : z = (R.length : ℤ) + 1
  · subst hz; rw [Function.update_self, Gs_pos (by omega), List.getD_append_right _ _ _ _ (by omega)]
    have : ((R.length : ℤ) + 1 - 1).toNat - R.length = 0 := by omega
    rw [this]; rfl
  · rw [Function.update_of_ne hz]
    rcases le_or_gt z 0 with h | h
    · exact Gs_nonpos h _
    · rw [Gs_pos h, Gs_pos h]
      rcases lt_or_gt_of_ne hz with h2 | h2
      · rw [List.getD_append _ _ _ _ (by omega)]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
end G
def Hyb (F1 F2 : ℤ → Sym) (k z : ℤ) : Sym := if z ≤ k then F1 z else F2 z
lemma Hyb_update (F1 F2 : ℤ → Sym) (k : ℤ) :
    Function.update (Hyb F1 F2 (k - 1)) k (F1 k) = Hyb F1 F2 k := by
  funext z
  by_cases hz : z = k
  · subst hz; simp [Hyb]
  · rw [Function.update_of_ne hz]; simp only [Hyb]; split_ifs <;> first | rfl | omega
lemma Hyb_low (F1 F2 : ℤ → Sym) (k : ℤ) (h : ∀ y ≤ k, F1 y = F2 y) : Hyb F1 F2 k = F2 := by
  funext z; simp only [Hyb]; split_ifs with h1
  · exact h z h1
  · rfl
lemma Hyb_high (F1 F2 : ℤ → Sym) (k : ℤ) (h : ∀ y, k < y → F1 y = F2 y) : Hyb F1 F2 k = F1 := by
  funext z; simp only [Hyb]; split_ifs with h1
  · rfl
  · exact (h z (by omega)).symm
lemma Hyb_gt {F1 F2 : ℤ → Sym} {k y : ℤ} (h : k < y) : Hyb F1 F2 k y = F2 y := by
  simp [Hyb, not_le.2 h]
section L
variable (p : WProg)
open Mi
lemma ins_loop (l : Fin (LL p)) (tw : Bool) (F1 F2 : ℤ → Sym) :
    ∀ (m : ℕ) (z : ℤ) (q : St p) (a : Sym), (∀ x, δ p q x = tIns p l a tw x) → a = F1 z →
      (∀ y, z ≤ y → y < z + m → F2 y ≠ none) → F2 (z + m) = none →
      (∀ y, z ≤ y → y < z + m → F1 (y + 1) = F2 y) →
      Reach (δ p) q (Hyb F1 F2 (z - 1)) z (2 * m + 1) (l, rI tw) (Hyb F1 F2 (z + m)) (z + m) := by
  intro m
  induction m with
  | zero =>
    intro z q a hq ha _ hn _
    have hr : Hyb F1 F2 (z - 1) z = none := by rw [Hyb_gt (by omega)]; simpa using hn
    have r := Reach.write (M := δ p) (q := q) (q' := (l, rI tw)) (G := Hyb F1 F2 (z - 1)) (h := z)
      (a := a) (by rw [hr, hq, tIns_none])
    rw [ha, Hyb_update] at r
    exact r.congr rfl (by simp) (by simp)
  | succ m ih =>
    intro z q a hq ha hne hn hsh
    have hx : F2 z ≠ none := hne z le_rfl (by push_cast; omega)
    have r1 := Reach.write (M := δ p) (q := q) (q' := (l, mv (F2 z) tw)) (G := Hyb F1 F2 (z - 1))
      (h := z) (a := a) (by rw [Hyb_gt (by omega), hq, tIns_some _ hx])
    rw [ha, Hyb_update] at r1
    have r2 := Reach.right (M := δ p) (q := (l, mv (F2 z) tw)) (q' := (l, ins (F2 z) tw))
      (G := Hyb F1 F2 z) (h := z) (δ_mv p _)
    have r3 := ih (z + 1) (l, ins (F2 z) tw) (F2 z) (fun x => δ_ins p x)
      (hsh z le_rfl (by push_cast; omega)).symm
      (fun y h1 h2 => hne y (by omega) (by push_cast; omega))
      (by rw [show z + 1 + (m : ℤ) = z + ((m + 1 : ℕ) : ℤ) by push_cast; ring]; exact hn)
      (fun y h1 h2 => hsh y (by omega) (by push_cast; omega))
    have r3' := r3.congrS (show Hyb F1 F2 (z + 1 - 1) = Hyb F1 F2 z by simp) rfl
    exact ((r1.trans r2).trans r3').congr (by ring)
      (by congr 1; push_cast; ring) (by push_cast; ring)
lemma del_loop (l : Fin (LL p)) (F1 F2 : ℤ → Sym) :
    ∀ (m : ℕ) (z : ℤ), (∀ y, z < y → y ≤ z + m → F2 y ≠ none) → F2 (z + m + 1) = none →
      (∀ y, z ≤ y → y ≤ z + m → F1 y = F2 (y + 1)) →
      Reach (δ p) (l, dRd) (Hyb F1 F2 (z - 1)) (z + 1) (4 * m + 3) (l, rB true)
        (Hyb F1 F2 (z + m)) (z + m - 1) := by
  intro m
  induction m with
  | zero =>
    intro z _ hn hsh
    have hr : Hyb F1 F2 (z - 1) (z + 1) = none := by rw [Hyb_gt (by omega)]; simpa using hn
    have r1 := Reach.left (M := δ p) (q := (l, dRd)) (q' := (l, dW none))
      (G := Hyb F1 F2 (z - 1)) (h := z + 1) (by rw [hr, δ_dRd])
    have r1' := r1.congr rfl rfl (show z + 1 - 1 = z by ring)
    have r2 := Reach.write (M := δ p) (q := (l, dW none)) (q' := (l, dL))
      (G := Hyb F1 F2 (z - 1)) (h := z) (a := none) (δ_dW_none p _)
    have hz : F1 z = none := by rw [hsh z le_rfl (by simp)]; simpa using hn
    have r2' := r2.congr rfl
      (show Function.update (Hyb F1 F2 (z - 1)) z none = Hyb F1 F2 z by
        rw [← hz]; exact Hyb_update F1 F2 z) rfl
    have r3 := Reach.left (M := δ p) (q := (l, dL)) (q' := (l, rB true))
      (G := Hyb F1 F2 z) (h := z) (δ_dL p _)
    exact ((r1'.trans r2').trans r3).congr (by ring) (by simp) (by simp)
  | succ m ih =>
    intro z hne hn hsh
    have hx : F2 (z + 1) ≠ none := hne (z + 1) (by omega) (by push_cast; omega)
    have r1 := Reach.left (M := δ p) (q := (l, dRd)) (q' := (l, dW (F2 (z + 1))))
      (G := Hyb F1 F2 (z - 1)) (h := z + 1) (by rw [Hyb_gt (by omega), δ_dRd])
    have r1' := r1.congr rfl rfl (show z + 1 - 1 = z by ring)
    have r2 := Reach.write (M := δ p) (q := (l, dW (F2 (z + 1)))) (q' := (l, dR1))
      (G := Hyb F1 F2 (z - 1)) (h := z) (a := F2 (z + 1)) (δ_dW_some p hx _)
    have r2' := r2.congr rfl
      (show Function.update (Hyb F1 F2 (z - 1)) z (F2 (z + 1)) = Hyb F1 F2 z by
        rw [← hsh z le_rfl (by push_cast; omega)]; exact Hyb_update F1 F2 z) rfl
    have r3 := Reach.right (M := δ p) (q := (l, dR1)) (q' := (l, dR2))
      (G := Hyb F1 F2 z) (h := z) (δ_dR1 p _)
    have r4 := Reach.right (M := δ p) (q := (l, dR2)) (q' := (l, dRd))
      (G := Hyb F1 F2 z) (h := z + 1) (δ_dR2 p _)
    have r5 := ih (z + 1) (fun y h1 h2 => hne y (by omega) (by push_cast; omega))
      (by rw [show z + 1 + (m : ℤ) + 1 = z + ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring]; exact hn)
      (fun y h1 h2 => hsh y (by omega) (by push_cast; omega))
    have r5' := r5.congrS (show Hyb F1 F2 (z + 1 - 1) = Hyb F1 F2 z by simp) rfl
    exact ((((r1'.trans r2').trans r3).trans r4).trans r5').congr (by ring)
      (by congr 1; push_cast; ring) (by push_cast; ring)
lemma retLeft {q : St p} (hq : ∀ x, x ≠ none → δ p q x = some (q, .move .left)) (G : ℤ → Sym)
    (E : ℕ) (hG : ∀ y : ℤ, 0 < y → y ≤ E → G y ≠ none) : Reach (δ p) q G E E q G 0 := by
  have := Reach.runLeftI (M := δ p) (q := q) (fun x => x ≠ none) hq E E
    (fun y h1 h2 => hG y (by omega) h2)
  simpa using this
end L
lemma creg_length_mono (c : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : (creg c a).length ≤ (creg c b).length := by
  rw [creg_length, creg_length]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
lemma creg_cell (c : ℕ → ℕ) {K j0 i : ℕ} (hj : j0 < K) (hi : i ≤ c j0) :
    (creg c K).getD ((creg c j0).length + i) none = if i < c j0 then some true else some false := by
  rw [creg_split c hj, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
    Nat.add_sub_cancel_left]
  unfold blk
  rw [List.append_assoc]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · have : i = c j0 := by omega
    subst this
    rw [List.getD_append_right _ _ _ _ (by simp)]; simp
lemma creg_update (c : ℕ → ℕ) {K j : ℕ} (hj : j < K) (v : ℕ) :
    creg (Function.update c j v) K = creg c j ++ blk v ++
      ((List.range (K - j - 1)).flatMap fun i => blk (c (j + 1 + i))) := by
  rw [creg_split _ hj, Function.update_self]
  congr 2
  · exact creg_congr (fun i hi => Function.update_of_ne (by omega) _ _)
  · funext i; rw [Function.update_of_ne (by omega)]
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
section W
variable (p : WProg)
open Mi
lemma Gs_cell (rem : List Bool) (c : ℕ → ℕ) {K j0 i : ℕ} (hj : j0 < K) (hi : i ≤ c j0) :
    Gs rem (creg c K) (((creg c j0).length : ℤ) + 1 + (i : ℤ)) =
      if i < c j0 then some true else some false := by
  rw [Gs_pos (by omega)]
  have : (((creg c j0).length : ℤ) + 1 + (i : ℤ) - 1).toNat = (creg c j0).length + i := by omega
  rw [this, creg_cell c hj hi]
lemma creg_length_update (c : ℕ → ℕ) {K j : ℕ} (hj : j < K) (v : ℕ) :
    (creg (Function.update c j v) K).length + c j = (creg c K).length + v := by
  rw [creg_update c hj, creg_split c hj]; simp [blk]; omega
lemma walk (l : Fin (LL p)) (r : Rt) (rem : List Bool) (c : ℕ → ℕ) {j : ℕ} (hj : j < KK p) :
    ∀ (m j0 : ℕ), j0 + m = j →
      Reach (δ p) (l, w r (toK p m)) (Gs rem (creg c (KK p))) (((creg c j0).length : ℤ) + 1)
        ((creg c j).length - (creg c j0).length) (l, w r (toK p 0)) (Gs rem (creg c (KK p)))
        (((creg c j).length : ℤ) + 1) := by
  intro m
  induction m with
  | zero => intro j0 h; subst h; simpa using Reach.zero (M := δ p) _ _ _
  | succ m ih =>
    intro j0 h
    have hj0 : j0 < KK p := by omega
    have hk : ((toK p (m + 1) : Fin _) : ℕ) = m + 1 := toK_val p (by omega)
    have r1 := Reach.runRightI (M := δ p) (q := (l, w r (toK p (m + 1)))) (fun x => x = some true)
      (fun x hx => by rw [hx]; exact δ_w_true p (by omega)) (G := Gs rem (creg c (KK p))) (c j0)
      (((creg c j0).length : ℤ) + 1) (fun y h1 h2 => by
        obtain ⟨i, rfl⟩ : ∃ i : ℕ, y = ((creg c j0).length : ℤ) + 1 + (i : ℤ) :=
          ⟨(y - ((creg c j0).length + 1)).toNat, by omega⟩
        show _ = _
        rw [Gs_cell rem c hj0 (by omega), if_pos (by omega)])
    have r2 := Reach.right (M := δ p) (q := (l, w r (toK p (m + 1)))) (q' := (l, w r (toK p m)))
      (G := Gs rem (creg c (KK p))) (h := ((creg c j0).length : ℤ) + 1 + ((c j0 : ℕ) : ℤ)) (by
        rw [Gs_cell rem c hj0 le_rfl, if_neg (lt_irrefl _), δ_w_false p (by omega), hk,
          Nat.add_sub_cancel])
    have r3 := ih (j0 + 1) (by omega)
    have hl : (creg c (j0 + 1)).length = (creg c j0).length + c j0 + 1 := by
      rw [creg_succ]; simp [blk]; omega
    have hmono := creg_length_mono c (show j0 + 1 ≤ j by omega)
    have r3' := r3.congrS rfl (show ((creg c (j0 + 1)).length : ℤ) + 1 =
      ((creg c j0).length : ℤ) + 1 + ((c j0 : ℕ) : ℤ) + 1 by rw [hl]; push_cast; ring)
    exact ((r1.trans r2).trans r3').congr (by omega) rfl rfl
lemma homeW {q q' : St p} (hq : δ p q none = some (q', .write none)) (rem : List Bool)
    (R : List Sym) : Reach (δ p) q (Gs rem R) 0 1 q' (Gs rem R) 0 :=
  (Reach.write (M := δ p) (by rw [Gs_zero]; exact hq)).congr rfl
    (Function.update_eq_self_iff.mpr Gs_zero.symm) rfl
lemma creg_zero (c : ℕ → ℕ) : creg c 0 = [] := rfl
lemma creg_ins_split (c : ℕ → ℕ) {K j : ℕ} (hj : j < K) : ∃ A B : List Sym,
    creg c K = A ++ B ∧ creg (Function.update c j (c j + 1)) K = A ++ some true :: B ∧
      A.length = (creg c j).length := by
  refine ⟨creg c j, blk (c j) ++ ((List.range (K - j - 1)).flatMap fun i => blk (c (j + 1 + i))),
    by rw [creg_split c hj, List.append_assoc], ?_, rfl⟩
  rw [creg_update c hj, List.append_assoc]; simp [blk, List.replicate_succ]
lemma insR (l : Fin (LL p)) (tw : Bool) (rem : List Bool) (c : ℕ → ℕ) {j : ℕ} (hj : j < KK p) :
    ∃ n ≤ 3 * (creg c (KK p)).length + 2,
      Reach (δ p) (l, w (.I tw) (toK p j)) (Gs rem (creg c (KK p))) 1 n (l, rI tw)
        (Gs rem (creg (Function.update c j (c j + 1)) (KK p))) 0 := by
  obtain ⟨A, B, hR, hR', hAl⟩ := creg_ins_split c hj
  have nf : ∀ x ∈ A ++ B, x ≠ none := hR ▸ creg_noneFree c _
  have nf' : ∀ x ∈ A ++ some true :: B, x ≠ none := hR' ▸ creg_noneFree _ _
  have r1 := walk p l (.I tw) rem c hj j 0 (by omega)
  simp only [creg_zero, List.length_nil, Nat.cast_zero, zero_add, Nat.sub_zero] at r1
  rw [← hAl, hR] at r1
  rw [hR, hR']
  have h0 : ((toK p 0 : Fin _) : ℕ) = 0 := toK_val p (by omega)
  have r2 := ins_loop p l tw (Gs rem (A ++ some true :: B)) (Gs rem (A ++ B)) B.length
    ((A.length : ℤ) + 1) (l, w (.I tw) (toK p 0)) (some true) (fun x => δ_w0_I p h0 x)
    (Gs_ins_mid A B _).symm
    (fun y h1 h2 => Gs_ne_none (by omega) (by simp only [List.length_append, List.length_cons]; omega) nf)
    (Gs_none_of_gt (by simp only [List.length_append, List.length_cons]; omega))
    (fun y h1 _ => Gs_ins_high A B _ h1)
  rw [Hyb_low _ _ _ (fun y hy => Gs_ins_low A B _ (by omega)),
    Hyb_high _ _ _ (fun y hy => by
      rw [Gs_none_of_gt (by simp only [List.length_append, List.length_cons]; omega), Gs_none_of_gt (by simp only [List.length_append, List.length_cons]; omega)])] at r2
  have r3 := retLeft p (q := (l, rI tw)) (fun x hx => δ_rI_some p hx)
    (Gs rem (A ++ some true :: B)) (A.length + B.length + 1)
    (fun y h1 h2 => Gs_ne_none h1 (by simp only [List.length_append, List.length_cons]; omega) nf')
  have r2' := r2.congr rfl rfl (show (A.length : ℤ) + 1 + (B.length : ℤ) =
    ((A.length + B.length + 1 : ℕ) : ℤ) by push_cast; ring)
  refine ⟨_, ?_, (r1.trans r2').trans r3⟩
  simp; omega
end W
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
section I
variable (p : WProg)
open Mi
lemma incR (l : Fin (LL p)) {j nx : ℕ} (hc : code p l = .inc j nx) (rem : List Bool)
    (c : ℕ → ℕ) (hj : j < KK p) :
    ∃ n ≤ 3 * (creg c (KK p)).length + 4,
      Reach (δ p) (l, ent) (Gs rem (creg c (KK p))) 0 n (toL p nx, ent)
        (Gs rem (creg (Function.update c j (c j + 1)) (KK p))) 0 := by
  have r0 := Reach.right (M := δ p) (q := (l, ent)) (q' := (l, w (.I false) (toK p j)))
    (G := Gs rem (creg c (KK p))) (h := 0) (δ_ent_inc p hc _)
  obtain ⟨n, hn, r1⟩ := insR p l false rem c hj
  have r2 := homeW p (q := (l, rI false)) (q' := (toL p nx, ent)) (by rw [δ_rI_false, hc]; rfl)
    rem (creg (Function.update c j (c j + 1)) (KK p))
  exact ⟨_, by omega, (r0.trans (r1.congrS rfl (by norm_num))).trans r2⟩
lemma creg_del_split (c : ℕ → ℕ) {K j : ℕ} (hj : j < K) (h0 : c j ≠ 0) : ∃ A B : List Sym,
    creg c K = A ++ some true :: B ∧ creg (Function.update c j (c j - 1)) K = A ++ B ∧
      A.length = (creg c j).length := by
  refine ⟨creg c j, blk (c j - 1) ++ ((List.range (K - j - 1)).flatMap fun i => blk (c (j + 1 + i))),
    ?_, by rw [creg_update c hj, List.append_assoc], rfl⟩
  rw [creg_split c hj, List.append_assoc]
  obtain ⟨v, hv⟩ : ∃ v, c j = v + 1 := ⟨c j - 1, by omega⟩
  rw [hv]; simp [blk, List.replicate_succ]
lemma decR (l : Fin (LL p)) {j nx : ℕ} (hc : code p l = .dec j nx) (rem : List Bool)
    (c : ℕ → ℕ) (hj : j < KK p) (hc0 : c j ≠ 0) :
    ∃ n ≤ 5 * (creg c (KK p)).length + 6,
      Reach (δ p) (l, ent) (Gs rem (creg c (KK p))) 0 n (toL p nx, ent)
        (Gs rem (creg (Function.update c j (c j - 1)) (KK p))) 0 := by
  obtain ⟨A, B, hR, hR', hAl⟩ := creg_del_split c hj hc0
  have nf : ∀ x ∈ A ++ some true :: B, x ≠ none := hR ▸ creg_noneFree c _
  have nf' : ∀ x ∈ A ++ B, x ≠ none := hR' ▸ creg_noneFree _ _
  have r0 := Reach.right (M := δ p) (q := (l, ent)) (q' := (l, w .D (toK p j)))
    (G := Gs rem (creg c (KK p))) (h := 0) (δ_ent_dec p hc _)
  have r1 := walk p l .D rem c hj j 0 (by omega)
  simp only [creg_zero, List.length_nil, Nat.cast_zero, zero_add, Nat.sub_zero] at r1
  rw [← hAl] at r1
  rw [hR] at r0 r1 ⊢
  rw [hR']
  have h0 : ((toK p 0 : Fin _) : ℕ) = 0 := toK_val p (by omega)
  have r2 := Reach.right (M := δ p) (q := (l, w .D (toK p 0))) (q' := (l, dRd))
    (G := Gs rem (A ++ some true :: B)) (h := (A.length : ℤ) + 1)
    (by rw [Gs_ins_mid]; exact δ_w0_D_true p h0)
  have r3 := del_loop p l (Gs rem (A ++ B)) (Gs rem (A ++ some true :: B)) B.length
    ((A.length : ℤ) + 1)
    (fun y h1 h2 => Gs_ne_none (by omega)
      (by simp only [List.length_append, List.length_cons]; omega) nf)
    (Gs_none_of_gt (by simp only [List.length_append, List.length_cons]; omega))
    (fun y h1 _ => (Gs_ins_high A B _ h1).symm)
  rw [Hyb_low _ _ _ (fun y hy => (Gs_ins_low A B _ (by omega)).symm),
    Hyb_high _ _ _ (fun y hy => by
      rw [Gs_none_of_gt (by simp only [List.length_append, List.length_cons]; omega),
        Gs_none_of_gt (by simp only [List.length_append, List.length_cons]; omega)])] at r3
  have r4 := retLeft p (q := (l, rB true)) (fun x hx => δ_rB_some p hx)
    (Gs rem (A ++ B)) (A.length + B.length)
    (fun y h1 h2 => Gs_ne_none h1 (by simp only [List.length_append]; omega) nf')
  have r5 := homeW p (q := (l, rB true)) (q' := (toL p nx, ent)) (by rw [δ_rB_none, hc]; rfl)
    rem (A ++ B)
  have r3' := r3.congr rfl rfl (show (A.length : ℤ) + 1 + (B.length : ℤ) - 1 =
    ((A.length + B.length : ℕ) : ℤ) by push_cast; ring)
  refine ⟨_, ?_, ((((r0.trans (r1.congrS rfl (by norm_num))).trans r2).trans r3').trans r4).trans r5⟩
  simp only [List.length_append, List.length_cons]; omega
lemma probeR (l : Fin (LL p)) (r : Rt) (b : Bool) (rem : List Bool) (c : ℕ → ℕ) {j : ℕ}
    (hj : j < KK p)
    (hd : δ p (l, w r (toK p 0)) (if 0 < c j then some true else some false) =
      some ((l, rB b), .move .left)) :
    ∃ n ≤ 2 * (creg c (KK p)).length + 2,
      Reach (δ p) (l, w r (toK p j)) (Gs rem (creg c (KK p))) 1 n
        (toL p ((code p l).tgt b), ent) (Gs rem (creg c (KK p))) 0 := by
  have r1 := walk p l r rem c hj j 0 (by omega)
  simp only [creg_zero, List.length_nil, Nat.cast_zero, zero_add, Nat.sub_zero] at r1
  have hcell := Gs_cell rem c hj (Nat.zero_le (c j))
  have r2 := Reach.left (M := δ p) (q := (l, w r (toK p 0))) (q' := (l, rB b))
    (G := Gs rem (creg c (KK p))) (h := ((creg c j).length : ℤ) + 1)
    (by rw [show ((creg c j).length : ℤ) + 1 = ((creg c j).length : ℤ) + 1 + ((0 : ℕ) : ℤ) by simp,
      hcell]; exact hd)
  have hm := creg_length_mono c hj.le
  have hlen := creg_length c (KK p)
  have hlen' : (creg c j).length < (creg c (KK p)).length := by
    rw [creg_split c hj]; simp [blk]
  have r3 := retLeft p (q := (l, rB b)) (fun x hx => δ_rB_some p hx) (Gs rem (creg c (KK p)))
    (creg c j).length (fun y h1 h2 => Gs_ne_none h1 (by omega) (creg_noneFree c _))
  have r4 := homeW p (q := (l, rB b)) (q' := (toL p ((code p l).tgt b), ent)) (δ_rB_none p) rem
    (creg c (KK p))
  exact ⟨_, by omega, ((r1.trans (r2.congr rfl rfl (by ring))).trans r3).trans r4⟩
lemma testR (l : Fin (LL p)) {j nz zr : ℕ} (hc : code p l = .test j nz zr) (rem : List Bool)
    (c : ℕ → ℕ) (hj : j < KK p) :
    ∃ n ≤ 2 * (creg c (KK p)).length + 3,
      Reach (δ p) (l, ent) (Gs rem (creg c (KK p))) 0 n (toL p (if c j ≠ 0 then nz else zr), ent)
        (Gs rem (creg c (KK p))) 0 := by
  have r0 := Reach.right (M := δ p) (q := (l, ent)) (q' := (l, w .T (toK p j)))
    (G := Gs rem (creg c (KK p))) (h := 0) (δ_ent_test p hc _)
  have h0 : ((toK p 0 : Fin _) : ℕ) = 0 := toK_val p (by omega)
  obtain ⟨n, hn, r1⟩ := probeR p l .T (decide (0 < c j)) rem c hj (by
    by_cases h : 0 < c j
    · rw [if_pos h, decide_eq_true h]; exact δ_w0_T p h0 true
    · rw [if_neg h, decide_eq_false h]; exact δ_w0_T p h0 false)
  have e : (Ins.test j nz zr).tgt (decide (0 < c j)) = if c j ≠ 0 then nz else zr := by
    by_cases h : c j = 0 <;> simp [Ins.tgt, h, Nat.pos_iff_ne_zero]
  rw [hc, e] at r1
  exact ⟨_, by omega, r0.trans (r1.congrS rfl (by norm_num))⟩
lemma decZR (l : Fin (LL p)) {j nx : ℕ} (hc : code p l = .dec j nx) (rem : List Bool)
    (c : ℕ → ℕ) (hj : j < KK p) (hc0 : c j = 0) :
    ∃ n ≤ 2 * (creg c (KK p)).length + 3,
      Reach (δ p) (l, ent) (Gs rem (creg c (KK p))) 0 n (toL p nx, ent)
        (Gs rem (creg c (KK p))) 0 := by
  have r0 := Reach.right (M := δ p) (q := (l, ent)) (q' := (l, w .D (toK p j)))
    (G := Gs rem (creg c (KK p))) (h := 0) (δ_ent_dec p hc _)
  have h0 : ((toK p 0 : Fin _) : ℕ) = 0 := toK_val p (by omega)
  obtain ⟨n, hn, r1⟩ := probeR p l .D true rem c hj (by
    rw [if_neg (by omega)]; exact δ_w0_D_false p h0)
  rw [hc] at r1
  exact ⟨_, by omega, r0.trans (r1.congrS rfl (by norm_num))⟩
lemma popNilR (l : Fin (LL p)) {j nx : ℕ} (hc : code p l = .pop j nx) (R : List Sym) :
    Reach (δ p) (l, ent) (Gs [] R) 0 2 (toL p nx, ent) (Gs [] R) 0 := by
  have r0 := Reach.left (M := δ p) (q := (l, ent)) (q' := (l, pL1)) (G := Gs [] R) (h := 0)
    (δ_ent_pop p hc _)
  have r1 := Reach.right (M := δ p) (q := (l, pL1)) (q' := (toL p nx, ent)) (G := Gs [] R)
    (h := 0 - 1) (by rw [Gs_neg_none (by simp), δ_pL1_none, hc]; rfl)
  exact (r0.trans r1).congr rfl rfl (by ring)
end I
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
section P
variable (p : WProg)
open Mi
lemma popR (l : Fin (LL p)) {j nx : ℕ} (hc : code p l = .pop j nx) (b : Bool) (r : List Bool)
    (c : ℕ → ℕ) (hj : j < KK p) :
    ∃ n ≤ 2 * r.length + 6 * (creg c (KK p)).length + 16,
      Reach (δ p) (l, ent) (Gs (b :: r) (creg c (KK p))) 0 n (toL p nx, ent)
        (Gs r (creg (Function.update c j (c j + if b then 2 else 1)) (KK p))) 0 := by
  have hcj : (code p l).j = j := by rw [hc]; rfl
  have r0 := Reach.left (M := δ p) (q := (l, ent)) (q' := (l, pL1))
    (G := Gs (b :: r) (creg c (KK p))) (h := 0) (δ_ent_pop p hc _)
  have r1 := Reach.left (M := δ p) (q := (l, pL1)) (q' := (l, pL2))
    (G := Gs (b :: r) (creg c (KK p))) (h := 0 - 1)
    (δ_pL1_some p (Gs_neg_ne (by simp only [List.length_cons]; push_cast; omega) (by omega)))
  have r2 := Reach.runLeftI (M := δ p) (q := (l, pL2)) (fun x => x ≠ none)
    (fun x hx => δ_pL2_some p hx) (G := Gs (b :: r) (creg c (KK p))) r.length (0 - 1 - 1)
    (fun y h1 h2 => Gs_neg_ne (by simp only [List.length_cons]; push_cast; omega) (by omega))
  have r3 := Reach.right (M := δ p) (q := (l, pL2)) (q' := (l, pRd))
    (G := Gs (b :: r) (creg c (KK p))) (h := 0 - 1 - 1 - (r.length : ℤ))
    (by rw [Gs_neg_none (by simp only [List.length_cons]; push_cast; omega)]; exact δ_pL2_none p)
  have r4 := Reach.write (M := δ p) (q := (l, pRd)) (q' := (l, pS b))
    (G := Gs (b :: r) (creg c (KK p))) (h := -((r.length : ℤ) + 1)) (a := none)
    (by rw [Gs_pop_head]; exact δ_pRd p b)
  rw [Gs_pop] at r4
  have r5 := Reach.right (M := δ p) (q := (l, pS b)) (q' := (l, pR b))
    (G := Gs r (creg c (KK p))) (h := -((r.length : ℤ) + 1)) (δ_pS p _)
  have r6 := Reach.runRightI (M := δ p) (q := (l, pR b)) (fun x => x ≠ none)
    (fun x hx => δ_pR_some p hx) (G := Gs r (creg c (KK p))) r.length
    (-((r.length : ℤ) + 1) + 1) (fun y h1 h2 => Gs_neg_ne (by omega) (by omega))
  have r7 := Reach.right (M := δ p) (q := (l, pR b)) (q' := (l, w (.I b) (toK p (code p l).j)))
    (G := Gs r (creg c (KK p))) (h := 0) (by rw [Gs_zero]; exact δ_pR_none p)
  rw [hcj] at r7
  obtain ⟨n1, hn1, r8⟩ := insR p l b r c hj
  have A := ((((((r0.trans r1).trans r2).trans
    (r3.congr rfl rfl (show _ = -((r.length : ℤ) + 1) by ring))).trans
    r4).trans r5).trans (r6.congr rfl rfl (show _ = (0 : ℤ) by ring))).trans
    ((r7.trans (r8.congrS rfl (by norm_num))))
  have hl1 := creg_length_update c hj (c j + 1)
  cases b with
  | false =>
    have r9 := homeW p (q := (l, rI false)) (q' := (toL p nx, ent)) (by rw [δ_rI_false, hc]; rfl)
      r (creg (Function.update c j (c j + 1)) (KK p))
    exact ⟨_, by omega, A.trans r9⟩
  | true =>
    have r9 := Reach.right (M := δ p) (q := (l, rI true)) (q' := (l, w (.I false) (toK p (code p l).j)))
      (G := Gs r (creg (Function.update c j (c j + 1)) (KK p))) (h := 0)
      (by rw [Gs_zero]; exact δ_rI_true p)
    rw [hcj] at r9
    obtain ⟨n2, hn2, r10⟩ := insR p l false r (Function.update c j (c j + 1)) hj
    rw [Function.update_self, Function.update_idem] at r10
    have r11 := homeW p (q := (l, rI false)) (q' := (toL p nx, ent)) (by rw [δ_rI_false, hc]; rfl)
      r (creg (Function.update c j (c j + 1 + 1)) (KK p))
    refine ⟨_, ?_, ((A.trans r9).trans (r10.congrS rfl (by norm_num))).trans r11⟩
    omega
end P
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
section S
variable (p : WProg)
open Mi
def Placed (q : WProg) (a e : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a + wsize q → code p i = instrAt q a e i
lemma placed_top : Placed p p 0 (wsize p) := by
  intro i _ h; simp [code, show i < wsize p by omega]
variable {p}
lemma Placed.seqL {q1 q2 : WProg} {a e : ℕ} (h : Placed p (.seq q1 q2) a e) :
    Placed p q1 a (a + wsize q1) := by
  intro i h1 h2; rw [h i h1 (by simp only [wsize]; omega)]; simp [instrAt, h2]
lemma Placed.seqR {q1 q2 : WProg} {a e : ℕ} (h : Placed p (.seq q1 q2) a e) :
    Placed p q2 (a + wsize q1) e := by
  intro i h1 h2; rw [h i (by omega) (by simp only [wsize]; omega)]
  simp [instrAt, show ¬ i < a + wsize q1 by omega]
lemma Placed.body {j : ℕ} {q : WProg} {a e : ℕ} (h : Placed p (.loop j q) a e) :
    Placed p q (a + 1) a := by
  intro i h1 h2; rw [h i (by omega) (by simp only [wsize]; omega)]
  simp [instrAt, show i ≠ a by omega]
lemma Placed.head {j : ℕ} {q : WProg} {a e : ℕ} (h : Placed p (.loop j q) a e) :
    code p a = .test j (a + 1) e := by
  rw [h a le_rfl (by simp only [wsize]; omega)]; simp [instrAt]
lemma Placed.inc {j a e : ℕ} (h : Placed p (.inc j) a e) : code p a = .inc j e := by
  rw [h a le_rfl (by simp only [wsize]; omega)]; rfl
lemma Placed.dec {j a e : ℕ} (h : Placed p (.dec j) a e) : code p a = .dec j e := by
  rw [h a le_rfl (by simp only [wsize]; omega)]; rfl
lemma Placed.pop {j a e : ℕ} (h : Placed p (.pop j) a e) : code p a = .pop j e := by
  rw [h a le_rfl (by simp only [wsize]; omega)]; rfl
variable (p)
lemma size_le {q : WProg} {c : ℕ → ℕ} {rem : List Bool} {c' : ℕ → ℕ} {rem' : List Bool} {t : ℕ}
    (hE : WEval q c rem c' rem' t) : maxVar q ≤ KK p →
      rem'.length + (creg c' (KK p)).length ≤ rem.length + (creg c (KK p)).length + t := by
  induction hE with
  | inc j c i =>
    intro hK
    have hj : j < KK p := by have := hK; simp only [maxVar] at this; omega
    have := creg_length_update c hj (c j + 1); omega
  | dec j c i =>
    intro hK
    have hj : j < KK p := by have := hK; simp only [maxVar] at this; omega
    have := creg_length_update c hj (c j - 1); omega
  | popNil j c => intro _; simp
  | popCons j c b i =>
    intro hK
    have hj : j < KK p := by have := hK; simp only [maxVar] at this; omega
    have := creg_length_update c hj (c j + if b then 2 else 1)
    simp only [List.length_cons]
    cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢; omega)
  | seq h1 h2 ih1 ih2 =>
    intro hK
    have hK' := hK; simp only [maxVar] at hK'
    have := ih1 (by omega); have := ih2 (by omega); omega
  | loopZero _ => intro _; simp
  | loopStep _ h1 h2 ih1 ih2 =>
    intro hK
    have hK' := hK; simp only [maxVar] at hK'
    have := ih1 (by omega); have := ih2 hK; omega
theorem sim {q : WProg} {c : ℕ → ℕ} {rem : List Bool} {c' : ℕ → ℕ} {rem' : List Bool} {t : ℕ}
    (hE : WEval q c rem c' rem' t) : ∀ a e : ℕ, Placed p q a e → a + wsize q ≤ wsize p →
      e ≤ wsize p → maxVar q ≤ KK p →
      ∃ n ≤ t * (10 * (rem.length + (creg c (KK p)).length + 2 * t + 3)),
        Reach (δ p) (toL p a, ent) (Gs rem (creg c (KK p))) 0 n (toL p e, ent)
          (Gs rem' (creg c' (KK p))) 0 := by
  induction hE with
  | inc j c i =>
    intro a e hP ha he hK
    have hj : j < KK p := by have := hK; simp only [maxVar] at this; omega
    have hc : code p (toL p a : ℕ) = .inc j e := by
      rw [toL_val p (by simp only [wsize] at ha; omega)]; exact hP.inc
    obtain ⟨n, hn, r⟩ := incR p (toL p a) hc i c hj
    exact ⟨n, by omega, r⟩
  | dec j c i =>
    intro a e hP ha he hK
    have hj : j < KK p := by have := hK; simp only [maxVar] at this; omega
    have hc : code p (toL p a : ℕ) = .dec j e := by
      rw [toL_val p (by simp only [wsize] at ha; omega)]; exact hP.dec
    by_cases hc0 : c j = 0
    · obtain ⟨n, hn, r⟩ := decZR p (toL p a) hc i c hj hc0
      rw [show c j - 1 = c j by omega, Function.update_eq_self]
      exact ⟨n, by omega, r⟩
    · obtain ⟨n, hn, r⟩ := decR p (toL p a) hc i c hj hc0
      exact ⟨n, by omega, r⟩
  | popNil j c =>
    intro a e hP ha he hK
    have hc : code p (toL p a : ℕ) = .pop j e := by
      rw [toL_val p (by simp only [wsize] at ha; omega)]; exact hP.pop
    exact ⟨2, by omega, popNilR p (toL p a) hc _⟩
  | popCons j c b i =>
    intro a e hP ha he hK
    have hj : j < KK p := by have := hK; simp only [maxVar] at this; omega
    have hc : code p (toL p a : ℕ) = .pop j e := by
      rw [toL_val p (by simp only [wsize] at ha; omega)]; exact hP.pop
    obtain ⟨n, hn, r⟩ := popR p (toL p a) hc b i c hj
    exact ⟨n, by simp only [List.length_cons]; omega, r⟩
  | @seq q1 q2 c c' c'' i i' i'' t1 t2 h1 h2 ih1 ih2 =>
    intro a e hP ha he hK
    have hK' := hK; simp only [maxVar] at hK'
    have hw : wsize (.seq q1 q2) = wsize q1 + wsize q2 := rfl
    obtain ⟨n1, hn1, r1⟩ := ih1 a (a + wsize q1) hP.seqL (by omega) (by omega) (by omega)
    obtain ⟨n2, hn2, r2⟩ := ih2 (a + wsize q1) e hP.seqR (by omega) he (by omega)
    have hs := size_le p h1 (by omega)
    refine ⟨n1 + n2, ?_, r1.trans r2⟩
    set N := i.length + (creg c (KK p)).length
    set X := 10 * (N + 2 * (t1 + t2 + 1) + 3)
    have e1 : t1 * (10 * (N + 2 * t1 + 3)) ≤ t1 * X := Nat.mul_le_mul_left _ (by omega)
    have e2 : t2 * (10 * (i'.length + (creg c' (KK p)).length + 2 * t2 + 3)) ≤ t2 * X :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : (t1 + t2 + 1) * X = t1 * X + t2 * X + X := by ring
    rw [e3]; omega
  | @loopZero j q c i hz =>
    intro a e hP ha he hK
    have hK' := hK; simp only [maxVar] at hK'
    have hc : code p (toL p a : ℕ) = .test j (a + 1) e := by
      rw [toL_val p (by simp only [wsize] at ha; omega)]; exact hP.head
    obtain ⟨n, hn, r⟩ := testR p (toL p a) hc i c (by omega)
    rw [if_neg (by omega)] at r
    exact ⟨n, by omega, r⟩
  | @loopStep j q c c' c'' i i' i'' t1 t2 hnz h1 h2 ih1 ih2 =>
    intro a e hP ha he hK
    have hK' := hK; simp only [maxVar] at hK'
    have hw : wsize (.loop j q) = wsize q + 1 := rfl
    have hc : code p (toL p a : ℕ) = .test j (a + 1) e := by
      rw [toL_val p (by omega)]; exact hP.head
    obtain ⟨n0, hn0, r0⟩ := testR p (toL p a) hc i c (by omega)
    rw [if_pos hnz] at r0
    obtain ⟨n1, hn1, r1⟩ := ih1 (a + 1) a hP.body (by omega) (by omega) (by omega)
    obtain ⟨n2, hn2, r2⟩ := ih2 a e hP ha he hK
    have hs := size_le p h1 (by omega)
    refine ⟨n0 + n1 + n2, ?_, (r0.trans r1).trans r2⟩
    set N := i.length + (creg c (KK p)).length
    set X := 10 * (N + 2 * (t1 + t2 + 1) + 3)
    have e1 : t1 * (10 * (N + 2 * t1 + 3)) ≤ t1 * X := Nat.mul_le_mul_left _ (by omega)
    have e2 : t2 * (10 * (i'.length + (creg c' (KK p)).length + 2 * t2 + 3)) ≤ t2 * X :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : (t1 + t2 + 1) * X = t1 * X + t2 * X + X := by ring
    rw [e3]; omega
end S
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
lemma init_At (w : List Bool) : At (Tape.mk₁ (w.map some)) (Gs w []) (-(w.length : ℤ)) := by
  intro i
  rcases i with k | k
  · simp only [Int.ofNat_eq_natCast]
    show (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth ((k : ℕ) : ℤ) = _
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk, ← List.getD_default_eq_getI]
    simp only [Gs]
    by_cases hk : k < w.length
    · rw [if_pos (by omega), if_pos (by omega)]
      have : ((w.length : ℤ) + (-(w.length : ℤ) + (k : ℤ))).toNat = k := by omega
      rw [this]; rfl
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      split_ifs <;> first | omega | rfl | simp
  · show (ListBlank.mk ([] : List Sym)).nth k = _
    rw [ListBlank.nth_mk]
    simp only [Gs]
    rw [if_pos (by omega), if_neg (by omega)]
    rfl
lemma creg_zero_fun (K : ℕ) : creg (fun _ => 0) K = List.replicate K (some false) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [creg_succ, ih, List.replicate_succ']; rfl
section F
variable (p : WProg)
open Mi
lemma iloop (l : Fin (LL p)) (w : List Bool) :
    ∀ (m k : ℕ), 1 ≤ m → k + m = KK p →
      Reach (δ p) (l, iw (toK p m)) (Gs w (List.replicate k (some false))) ((k : ℤ) + 1) (2 * m)
        (l, rH) (Gs w (List.replicate (k + m) (some false))) ((k : ℤ) + m - 1) := by
  intro m
  induction m with
  | zero => intro k h; omega
  | succ m ih =>
    intro k _ hkm
    have r1 := Reach.write (M := δ p) (q := (l, iw (toK p (m + 1)))) (q' := (l, im (toK p (m + 1))))
      (G := Gs w (List.replicate k (some false))) (h := (k : ℤ) + 1) (a := some false) (δ_iw p _)
    have e1 : Function.update (Gs w (List.replicate k (some false))) ((k : ℤ) + 1) (some false) =
        Gs w (List.replicate (k + 1) (some false)) := by
      have := Gs_snoc (rem := w) (R := List.replicate k (some false)) (some false)
      rw [List.length_replicate, ← List.replicate_succ'] at this; exact this
    rw [e1] at r1
    have hk : ((toK p (m + 1) : Fin _) : ℕ) = m + 1 := toK_val p (by omega)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have r2 := Reach.left (M := δ p) (q := (l, im (toK p (0 + 1)))) (q' := (l, rH))
        (G := Gs w (List.replicate (k + 1) (some false))) (h := (k : ℤ) + 1)
        (δ_im_le p (by omega) _)
      exact (r1.trans r2).congr rfl rfl (by push_cast; ring)
    · have r2 := Reach.right (M := δ p) (q := (l, im (toK p (m + 1)))) (q' := (l, iw (toK p m)))
        (G := Gs w (List.replicate (k + 1) (some false))) (h := (k : ℤ) + 1)
        (by rw [δ_im_gt p (by omega), hk, Nat.add_sub_cancel])
      have r3 := ih (k + 1) h0 (by omega)
      have r3' := r3.congrS rfl (show ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 1 + 1 by push_cast; ring)
      exact ((r1.trans r2).trans r3').congr (by ring) (by rw [show k + 1 + m = k + (m + 1) by ring])
        (by push_cast; ring)
lemma initR (w : List Bool) :
    ∃ n ≤ w.length + 3 * KK p + 2,
      Reach (δ p) (toL p 0, sc) (Gs w []) (-(w.length : ℤ)) n (toL p 0, ent)
        (Gs w (creg (fun _ => 0) (KK p))) 0 := by
  have hK := maxVar_pos p
  have r1 := Reach.runRightI (M := δ p) (q := (toL p 0, sc)) (fun x => x ≠ none)
    (fun x hx => δ_sc_some p hx) (G := Gs w []) w.length (-(w.length : ℤ))
    (fun y h1 h2 => Gs_neg_ne h1 (by omega))
  have r2 := Reach.right (M := δ p) (q := (toL p 0, sc)) (q' := (toL p 0, iw (toK p (KK p))))
    (G := Gs w []) (h := 0) (by rw [Gs_zero]; exact δ_sc_none p)
  have r3 := iloop p (toL p 0) w (KK p) 0 hK (by omega)
  simp only [List.replicate_zero, Nat.cast_zero, zero_add] at r3
  have r4 := retLeft p (q := (toL p 0, rH)) (fun x hx => δ_rH_some p hx)
    (Gs w (List.replicate (KK p) (some false))) (KK p - 1)
    (fun y h1 h2 => Gs_ne_none h1 (by simp; omega) (by simp))
  have r5 := homeW p (q := (toL p 0, rH)) (q' := (toL p 0, ent)) (δ_rH_none p) w
    (List.replicate (KK p) (some false))
  rw [creg_zero_fun]
  refine ⟨_, ?_, (((r1.congr rfl rfl (by ring)).trans (((r2.congr rfl rfl (by norm_num)).trans r3).congr rfl rfl
    (show ((KK p : ℕ) : ℤ) - 1 = ((KK p - 1 : ℕ) : ℤ) by
      rw [Nat.cast_sub (show 1 ≤ KK p from hK), Nat.cast_one]))).trans r4).trans r5⟩
  omega
lemma finalR (rem : List Bool) (c : ℕ → ℕ) :
    Reach (δ p) (toL p (wsize p), ent) (Gs rem (creg c (KK p))) 0 2
      (toL p (wsize p), if decide (c 0 ≠ 0) then acc else rej)
      (Gs rem (creg c (KK p))) 1 := by
  have hK := maxVar_pos p
  have hc : code p (toL p (wsize p) : ℕ) = .halt := by
    rw [toL_val p le_rfl]; simp [code]
  have r1 := Reach.right (M := δ p) (q := (toL p (wsize p), ent)) (q' := (toL p (wsize p), fR))
    (G := Gs rem (creg c (KK p))) (h := 0) (δ_ent_halt p hc _)
  have hcell := Gs_cell rem c (K := KK p) (j0 := 0) (i := 0) hK (Nat.zero_le _)
  simp only [creg_zero, List.length_nil, Nat.cast_zero, zero_add, add_zero] at hcell
  have hv : Gs rem (creg c (KK p)) 1 = some (decide (c 0 ≠ 0)) := by
    rw [hcell]; by_cases h : c 0 = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  have r2 := Reach.write (M := δ p) (q := (toL p (wsize p), fR))
    (q' := (toL p (wsize p), if decide (c 0 ≠ 0) then acc else rej))
    (G := Gs rem (creg c (KK p))) (h := 0 + 1) (a := some (decide (c 0 ≠ 0)))
    (by rw [zero_add, hv]; exact δ_fR p _)
  rw [zero_add, ← hv, Function.update_eq_self] at r2
  exact (r1.trans r2).congr rfl rfl (by ring)
end F
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag.TM
open Turing
section T
variable {Λ Λ' : Type} [Inhabited Λ] [Inhabited Λ']
def mapM (M : TM0.Machine Sym Λ) (E : Λ ≃ Λ') : TM0.Machine Sym Λ' :=
  fun q a => (M (E.symm q) a).map (fun x => (E x.1, x.2))
lemma step_mapM (M : TM0.Machine Sym Λ) (E : Λ ≃ Λ') (q : Λ) (T : Tape Sym) :
    TM0.step (mapM M E) ⟨E q, T⟩ =
      (TM0.step M ⟨q, T⟩).map (fun c => (⟨E c.q, c.Tape⟩ : TM0.Cfg Sym Λ')) := by
  cases h : M q T.1 with
  | none => simp [TM0.step, mapM, h]
  | some x => simp [TM0.step, mapM, h]
lemma steps_mapM (M : TM0.Machine Sym Λ) (E : Λ ≃ Λ') {t : ℕ} {a b : TM0.Cfg Sym Λ}
    (hs : Steps M t a b) : Steps (mapM M E) t ⟨E a.q, a.Tape⟩ ⟨E b.q, b.Tape⟩ := by
  induction hs with
  | refl => exact Steps.refl _
  | @step t a b c h _ ih =>
    refine Steps.step ?_ ih
    rw [step_mapM, h]; rfl
end T
lemma exists_equiv (p : WProg) : ∃ (k : ℕ) (E : St p ≃ Fin (k + 1)), E default = 0 := by
  classical
  have hc : 0 < Fintype.card (St p) := Fintype.card_pos
  let e1 : St p ≃ Fin (Fintype.card (St p) - 1 + 1) :=
    (Fintype.equivFin _).trans (finCongr (by omega))
  exact ⟨_, e1.trans (Equiv.swap (e1 default) 0), by simp⟩
lemma default_eq (p : WProg) : (default : St p) = (toL p 0, Mi.sc) :=
  Prod.ext (Fin.ext (toL_val p (Nat.zero_le _)).symm) rfl
lemma fin_default (k : ℕ) : (default : Fin (k + 1)) = 0 := rfl
lemma quad_bound (K n t n1 n2 : ℕ) (hn1 : n1 ≤ n + 3 * K + 2)
    (hn2 : n2 ≤ t * (10 * (n + K + 2 * t + 3))) :
    n1 + n2 + 2 ≤ 20 * (K + 4) * (t + n + 1) ^ 2 := by
  set u := t + n + 1 with hu
  have hu1 : 1 ≤ u := by omega
  have h1 : n + K + 2 * t + 3 ≤ (K + 3) * u := by nlinarith
  have h2 : t * (10 * (n + K + 2 * t + 3)) ≤ u * (10 * ((K + 3) * u)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : n + 3 * K + 4 ≤ (3 * K + 4) * u := by nlinarith
  have h4 : (3 * K + 4) * u ≤ (3 * K + 4) * u ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith
end IPPComplexities.Unconditional.Diag.TM
namespace IPPComplexities.Unconditional.Diag
open Turing
theorem _root_.solution (p : WProg) : ∃ (M : Decider) (C : ℕ), 0 < C ∧
    ∀ (w : List Bool) (c : ℕ → ℕ) (i : List Bool) (t : ℕ), WEval p (fun _ => 0) w c i t →
      ∃ s, s ≤ C * (t + w.length + 1) ^ 2 ∧ StopsWith M w s (decide (c 0 ≠ 0)) := by
  obtain ⟨k, E, hE0⟩ := TM.exists_equiv p
  refine ⟨⟨k, TM.mapM (TM.δ p) E, fun q => TM.verd p (E.symm q)⟩, 20 * (TM.KK p + 4),
    by positivity, ?_⟩
  intro w c i t hW
  obtain ⟨n1, hn1, r1⟩ := TM.initR p w
  obtain ⟨n2, hn2, r2⟩ := TM.sim p hW 0 (TM.wsize p) (TM.placed_top p) (by simp) le_rfl le_rfl
  have r3 := TM.finalR p i c
  obtain ⟨T', hS, -⟩ := ((r1.trans r2).trans r3) _ (TM.init_At w)
  have hS' := TM.steps_mapM (TM.δ p) E hS
  have hlen : (TM.creg (fun _ => 0) (TM.KK p)).length = TM.KK p := by
    rw [TM.creg_zero_fun, List.length_replicate]
  rw [hlen] at hn2
  refine ⟨n1 + n2 + 2, TM.quad_bound _ _ _ _ _ hn1 hn2, ?_⟩
  have hrun : machineRun ⟨k, TM.mapM (TM.δ p) E, fun q => TM.verd p (E.symm q)⟩ w (n1 + n2 + 2) =
      ⟨E (TM.toL p (TM.wsize p), if decide (c 0 ≠ 0) then TM.Mi.acc else TM.Mi.rej), T'⟩ := by
    unfold machineRun machineStep TM0.init
    have e0 : (default : Fin (k + 1)) = E (TM.toL p 0, TM.Mi.sc) := by
      rw [← TM.default_eq, hE0]; rfl
    rw [e0]
    exact TM.steps_iterate hS'
  unfold StopsWith
  rw [hrun]
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [TM.step_mapM (TM.δ p) E]
    by_cases h : c 0 = 0
    · simp [h, TM0.step, TM.δ_rej]
    · simp [h, TM0.step, TM.δ_acc]
  · dsimp only
    rw [Equiv.symm_apply_apply]
    by_cases h : c 0 = 0 <;> simp [h, TM.verd]
end IPPComplexities.Unconditional.Diag
