-- Prove2me | solution 1 for RelativisticZK205.ThreeCol.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:46.330676+00:00
-- url     : https://prove2.me/submissions/5460971f-8066-434d-89fd-217843ab5089

import Mathlib
import Definitions.hex_a2.hex_b6.Def_RelativisticZK205_ThreeCol_Simulator
import Definitions.hex_a6.hex_a7.Def_RelativisticZK205_ThreeCol_Verifier

namespace RelativisticZK205.ThreeCol

namespace Wiring
variable {F : BoxFamily}

@[simp] theorem exec_done {X Y A B : Type} (outA : A → X) (outB : B → Y) (a : A) (b : B) :
    (done (F := F) outA outB).exec a b = PMF.pure (outA a, outB b) := by rw [exec]

@[simp] theorem exec_call {X Y A B A' B' : Type} (k : F.K) (inA : A → F.InA k) (inB : B → F.InB k)
    (updA : A → F.OutA k → A') (updB : B → F.OutB k → B') (next : Wiring F X Y A' B') (a : A) (b : B) :
    (call k inA inB updA updB next).exec a b =
      (F.box k (inA a) (inB b)).bind fun o => next.exec (updA a o.1) (updB b o.2) := by rw [exec]

theorem exec_pre {X Y A B A₀ B₀ : Type} (f : A₀ → A) (g : B₀ → B) (w : Wiring F X Y A B)
    (a : A₀) (b : B₀) : (w.pre f g).exec a b = w.exec (f a) (g b) := by
  cases w <;> simp only [pre, exec_done, exec_call] <;> rfl

theorem exec_comp {A B A' B' X Y : Type} (w₁ : Wiring F A' B' A B) (w₂ : Wiring F X Y A' B')
    (a : A) (b : B) : (w₁.comp w₂).exec a b = (w₁.exec a b).bind fun p => w₂.exec p.1 p.2 := by
  induction w₁ generalizing X Y with
  | done outA outB => simp [comp, exec_pre]
  | call k inA inB updA updB next ih =>
    simp only [comp, exec_call, PMF.bind_bind]
    congr 1; funext o; exact ih _ _ _
end Wiring

/-- uniform characterization -/
theorem pmf_eq_uniformOfFinset {α : Type} [Fintype α] (p : PMF α) (S : Finset α)
    (hS : S.Nonempty) (h0 : ∀ x ∉ S, p x = 0) (hc : ∀ x ∈ S, ∀ y ∈ S, p x = p y) :
    p = PMF.uniformOfFinset S hS := by
  have hx₀ : hS.choose ∈ S := hS.choose_spec
  set x₀ := hS.choose
  have hsum : ∑ x, p x = 1 := by
    have := p.tsum_coe
    rwa [tsum_fintype] at this
  have hsum2 : ∑ x, p x = S.card * p x₀ := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => h0 x hx)]
    rw [Finset.sum_congr rfl (fun x hx => hc x hx x₀ hx₀)]
    simp
  have hp : p x₀ = (S.card : ENNReal)⁻¹ := by
    rw [hsum2] at hsum
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
  ext x
  rw [PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ S
  · rw [if_pos hx, hc x hx x₀ hx₀, hp]
  · rw [if_neg hx, h0 x hx]

theorem map_apply_injective {α β : Type} (p : PMF α) (f : α → β) (hf : Function.Injective f)
    (a : α) : (p.map f) (f a) = p a := by
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [Ne.symm (hf.ne hb)]

theorem uniform_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  ext x
  rw [show x = e (e.symm x) by simp, map_apply_injective _ _ e.injective]
  simp
theorem prBox_support {a b : Bool} {o : Bool × Bool} (h : o ∈ (prBox a b).support) :
    xor o.1 o.2 = (a && b) := by
  simpa [prBox, PMF.mem_support_uniformOfFinset_iff, prSolutions] using h

@[simp] theorem simFamily_box_pr : simFamily.box SimBox.pr = prBox := rfl
@[simp] theorem simFamily_box_colzk : simFamily.box SimBox.colzk = threeColZK := rfl

theorem exec_call_pr {X Y A B A' B' : Type} (inA : A → Bool) (inB : B → Bool)
    (updA : A → Bool → A') (updB : B → Bool → B') (next : Wiring simFamily X Y A' B') (a : A) (b : B) :
    (Wiring.call (F := simFamily) SimBox.pr inA inB updA updB next).exec a b =
      (prBox (inA a) (inB b)).bind fun o : Bool × Bool => next.exec (updA a o.1) (updB b o.2) :=
  Wiring.exec_call (F := simFamily) SimBox.pr inA inB updA updB next a b

theorem exec_call_colzk {X Y A B A' B' : Type} (inA : A → ColzkIn) (inB : B → ColzkIn)
    (updA : A → ColzkOut → A') (updB : B → ColzkOut → B') (next : Wiring simFamily X Y A' B')
    (a : A) (b : B) :
    (Wiring.call (F := simFamily) SimBox.colzk inA inB updA updB next).exec a b =
      (threeColZK (inA a) (inB b)).bind fun o : ColzkOut × ColzkOut =>
        next.exec (updA a o.1) (updB b o.2) :=
  Wiring.exec_call (F := simFamily) SimBox.colzk inA inB updA updB next a b

theorem cmpStep_exec {C D : Type} (actA : C → Bool) (actB : D → Bool) (k : ℕ) (c : C) (i : ℕ)
    (x : Bool) (d : D) (i' : ℕ) (x' : Bool) :
    (cmpStep actA actB k).exec (c, i, x) (d, i', x') =
      (prBox (if actA c then x else false) (if actB d then bit i' k else false)).bind fun o =>
        (prBox (if actA c then !bit i k else false) (if actB d then x' else false)).bind fun o2 =>
          PMF.pure ((c, i, xor (xor (x && !bit i k) o.1) o2.1),
            (d, i', xor (xor (x' && bit i' k) o.2) o2.2)) := by
  unfold cmpStep
  erw [Wiring.exec_call]
  congr 1; funext o
  erw [Wiring.exec_call]
  congr 1; funext o2
  erw [Wiring.exec_done]
  rfl

theorem cmpStep_support {C D : Type} (actA : C → Bool) (actB : D → Bool) (k : ℕ)
    (c : C) (i : ℕ) (x : Bool) (d : D) (i' : ℕ) (x' : Bool) :
    ∀ p ∈ ((cmpStep actA actB k).exec (c, i, x) (d, i', x')).support,
      p.1.1 = c ∧ p.1.2.1 = i ∧ p.2.1 = d ∧ p.2.2.1 = i' ∧
      (actA c = true → actB d = true →
        xor p.1.2.2 p.2.2.2 = (xor x x' && xor (!bit i k) (bit i' k))) := by
  intro p hp
  simp only [cmpStep_exec, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨o, ho, o2, ho2, rfl⟩ := hp
  have h1 := prBox_support ho
  have h2 := prBox_support ho2
  refine ⟨rfl, rfl, rfl, rfl, fun ha hb => ?_⟩
  simp only [ha, hb, if_true] at h1 h2 ⊢
  revert h1 h2
  cases o.1 <;> cases o.2 <;> cases o2.1 <;> cases o2.2 <;> cases x <;> cases x' <;>
    cases bit i k <;> cases bit i' k <;> decide

theorem cmpSteps_support {C D : Type} (actA : C → Bool) (actB : D → Bool) (ks : List ℕ)
    (c : C) (i : ℕ) (d : D) (i' : ℕ) : ∀ (x x' : Bool),
    ∀ p ∈ ((cmpSteps actA actB ks).exec (c, i, x) (d, i', x')).support,
      p.1.1 = c ∧ p.1.2.1 = i ∧ p.2.1 = d ∧ p.2.2.1 = i' ∧
      (actA c = true → actB d = true →
        xor p.1.2.2 p.2.2.2 = (xor x x' && ks.all fun k => xor (!bit i k) (bit i' k))) := by
  induction ks with
  | nil =>
    intro x x' p hp
    simp only [cmpSteps, Wiring.exec_done, Wiring.exec_call, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp; simp
  | cons k ks ih =>
    intro x x' p hp
    simp only [cmpSteps, Wiring.exec_comp, PMF.mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := cmpStep_support actA actB k c i x d i' x' q hq
    obtain ⟨q1, ⟨q12, q13⟩⟩ := q.1
    have hq' : q = ((c, i, q.1.2.2), (d, i', q.2.2.2)) := by
      ext <;> simp [hq1, hq2, hq3, hq4]
    rw [hq'] at hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ _ p hp
    refine ⟨h1, h2, h3, h4, fun ha hb => ?_⟩
    rw [h5 ha hb, hq5 ha hb, List.all_cons, Bool.and_assoc]

theorem comparatorW_support {C D : Type} (actA : C → Bool) (actB : D → Bool) (h : ℕ)
    (c : C) (i : ℕ) (d : D) (i' : ℕ) :
    ∀ p ∈ ((comparatorW actA actB h).exec (c, i) (d, i')).support,
      p.1.1 = c ∧ p.2.1 = d ∧
      (1 ≤ h → actA c = true → actB d = true →
        xor p.1.2 p.2.2 = (List.range h).all fun k => xor (!bit i k) (bit i' k)) := by
  intro p hp
  simp only [comparatorW, Wiring.exec_pre, Wiring.exec_comp, Wiring.exec_done, Wiring.exec_call,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, -, h3, -, h5⟩ := cmpSteps_support actA actB _ c i d i' _ _ q hq
  refine ⟨h1, h3, fun hh ha hb => ?_⟩
  rw [h5 ha hb]
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [List.range_eq_range', List.range'_succ, List.all_cons]
  simp

theorem comparator_invariant' (k : ℕ) (hk : 1 ≤ k) (i i' : ℕ) :
    ∀ p ∈ (comparator k i i').support,
      xor p.1 p.2 = (List.range k).all fun m => xor (!bit i m) (bit i' m) := by
  intro p hp
  simp only [comparator, PMF.support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (comparatorW_support _ _ k () i () i' q hq).2.2 hk rfl rfl

theorem all_bits_eq (h a b : ℕ) (ha : a < 2 ^ h) (hb : b < 2 ^ h) :
    ((List.range h).all fun k => xor (!bit a k) (bit b k)) = decide (a = b) := by
  have key : ∀ x y : Bool, xor (!x) y = decide (x = y) := by decide
  simp only [key]
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro H
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < h
    · exact H k hk
    · push Not at hk
      have h2 : 2 ^ h ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  · rintro rfl k _; rfl

theorem fin_lt_two_pow_clog {n : ℕ} (a : Fin n) : (a : ℕ) < 2 ^ Nat.clog 2 n :=
  lt_of_lt_of_le a.isLt (Nat.le_pow_clog (by norm_num) n)

theorem one_le_clog_of_valid {n : ℕ} (G : SimpleGraph (Fin n)) (q : Query n) (hq : IsValid G q) :
    1 ≤ Nat.clog 2 n := by
  have h1 : (q.1 : ℕ) < q.2.1 := hq.1
  have h2 : (q.2.1 : ℕ) < n := q.2.1.isLt
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem cmpUV_support (u v : Bool) (s t : SimState n) :
    ∀ p ∈ ((cmpUV G u v).exec s t).support, ∃ b b' : Bool,
      p = ((s.1, setZ s.2 u v b), (t.1, setZ t.2 u v b')) ∧
      (IsValid G s.1 → IsValid G t.1 → xor b b' = decide (labelOf u s.1 = labelOf v t.1)) := by
  intro p hp
  simp only [cmpUV, Wiring.exec_pre, Wiring.exec_comp, Wiring.exec_done,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, h2, h3⟩ := comparatorW_support _ _ _ s _ t _ q hq
  refine ⟨q.1.2, q.2.2, by rw [h1, h2], fun hs ht => ?_⟩
  rw [h3 (one_le_clog_of_valid G _ hs) (by simpa using hs) (by simpa using ht)]
  rw [all_bits_eq _ _ _ (fin_lt_two_pow_clog _) (fin_lt_two_pow_clog _)]
  simp [Fin.val_inj]

theorem preprocess_support (q₁ q₂ : Query n) :
    ∀ p ∈ (preprocess G q₁ q₂).support, p.1.1 = q₁ ∧ p.2.1 = q₂ ∧
      (IsValid G q₁ → IsValid G q₂ → ∀ u v,
        xor (p.1.2 u v) (p.2.2 u v) = decide (labelOf u q₁ = labelOf v q₂)) := by
  intro p hp
  simp only [preprocess, preprocessW, Wiring.exec_pre, Wiring.exec_comp, Wiring.exec_done,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨p1, hp1, p2, hp2, p3, hp3, p4, hp4, rfl⟩ := hp
  obtain ⟨b1, b1', rfl, hb1⟩ := cmpUV_support G _ _ _ _ p1 hp1
  obtain ⟨b2, b2', rfl, hb2⟩ := cmpUV_support G _ _ _ _ p2 hp2
  obtain ⟨b3, b3', rfl, hb3⟩ := cmpUV_support G _ _ _ _ p3 hp3
  obtain ⟨b4, b4', rfl, hb4⟩ := cmpUV_support G _ _ _ _ p4 hp4
  refine ⟨rfl, rfl, fun h1 h2 u v => ?_⟩
  cases u <;> cases v <;> simp [setZ, hb1 h1 h2, hb2 h1 h2, hb3 h1 h2, hb4 h1 h2]

end

end RelativisticZK205.ThreeCol


namespace RelativisticZK205.ThreeCol

theorem xor_eq_decide_ne (a b : Bool) : xor a b = decide (a ≠ b) := by
  cases a <;> cases b <;> decide

/-- The match pattern of two queries. -/
def matchPat {n : ℕ} (q₁ q₂ : Query n) : Bool → Bool → Bool :=
  fun u v => decide (labelOf u q₁ = labelOf v q₂)

theorem validPattern_matchPat {n : ℕ} (q₁ q₂ : Query n) (h₁ : q₁.1 ≠ q₁.2.1)
    (h₂ : q₂.1 ≠ q₂.2.1) : ValidPattern (matchPat q₁ q₂) := by
  obtain ⟨i, j, r⟩ := q₁
  obtain ⟨i', j', r'⟩ := q₂
  simp only at h₁ h₂
  intro u v
  cases u <;> cases v <;> simp only [matchPat, labelOf] <;> simp <;> grind

theorem IsValid.ne {n : ℕ} {G : SimpleGraph (Fin n)} {q : Query n} (h : IsValid G q) :
    q.1 ≠ q.2.1 := ne_of_lt h.1

end RelativisticZK205.ThreeCol


namespace RelativisticZK205.ThreeCol

theorem map_uniformOfFinset_eq_uniform {α β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset α) (hS : S.Nonempty) (f : α → β)
    (hcard : ∀ x : β, (S.filter fun a => f a = x).card * Fintype.card β = S.card) :
    (PMF.uniformOfFinset S hS).map f = PMF.uniformOfFintype β := by
  ext x
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFinset_apply, PMF.uniformOfFintype_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← hcard x]
  have hk : (S.filter fun a => f a = x).card ≠ 0 := by
    intro h0
    have := hcard x
    rw [h0, zero_mul] at this
    exact hS.card_pos.ne' this.symm
  push_cast
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast hk))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_comm _ (Fintype.card β : ENNReal)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hk) (ENNReal.natCast_ne_top _), mul_one]

/-- Build a pattern from its four bits. -/
def mkPat (b00 b01 b10 b11 : Bool) : Bool → Bool → Bool := fun u v =>
  if u then (if v then b11 else b10) else (if v then b01 else b00)

theorem eq_mkPat (m : Bool → Bool → Bool) :
    m = mkPat (m false false) (m false true) (m true false) (m true true) := by
  funext u v; cases u <;> cases v <;> rfl

set_option maxRecDepth 100000 in
theorem colzk_card_aux : ∀ b00 b01 b10 b11 s : Bool, ValidPattern (mkPat b00 b01 b10 b11) →
    ∀ x : ColzkOut,
      ((colzkSolutions (mkPat b00 b01 b10 b11) s).filter (fun p => p.1 = x)).card * 9 =
        (colzkSolutions (mkPat b00 b01 b10 b11) s).card ∧
      ((colzkSolutions (mkPat b00 b01 b10 b11) s).filter (fun p => p.2 = x)).card * 9 =
        (colzkSolutions (mkPat b00 b01 b10 b11) s).card := by
  decide +kernel

theorem colzk_card (m : Bool → Bool → Bool) (s : Bool) (hm : ValidPattern m) (x : ColzkOut) :
    ((colzkSolutions m s).filter (fun p => p.1 = x)).card * 9 = (colzkSolutions m s).card ∧
    ((colzkSolutions m s).filter (fun p => p.2 = x)).card * 9 = (colzkSolutions m s).card := by
  rw [eq_mkPat m] at hm ⊢
  exact colzk_card_aux _ _ _ _ _ hm x

set_option maxRecDepth 100000 in
theorem univ_card_aux : ∀ x : ColzkOut,
    ((Finset.univ : Finset (ColzkOut × ColzkOut)).filter (fun p => p.1 = x)).card * 9 = 81 ∧
    ((Finset.univ : Finset (ColzkOut × ColzkOut)).filter (fun p => p.2 = x)).card * 9 = 81 := by
  decide +kernel

theorem card_colzkOut : Fintype.card ColzkOut = 9 := by decide

theorem threeColZK_fst (a b : ColzkIn) :
    (threeColZK a b).map Prod.fst = PMF.uniformOfFintype ColzkOut := by
  unfold threeColZK
  simp only
  split_ifs with hv
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (colzk_card _ _ hv x).1
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (univ_card_aux x).1

theorem threeColZK_snd (a b : ColzkIn) :
    (threeColZK a b).map Prod.snd = PMF.uniformOfFintype ColzkOut := by
  unfold threeColZK
  simp only
  split_ifs with hv
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (colzk_card _ _ hv x).2
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (univ_card_aux x).2

theorem threeColZK_ns' :
    (∀ a b : ColzkIn, (threeColZK a b).map Prod.fst = PMF.uniformOfFintype ColzkOut) ∧
    (∀ a b : ColzkIn, (threeColZK a b).map Prod.snd = PMF.uniformOfFintype ColzkOut) ∧
    IsNoSignalling threeColZK :=
  ⟨threeColZK_fst, threeColZK_snd,
    fun a b b' => by rw [threeColZK_fst, threeColZK_fst],
    fun a a' b => by rw [threeColZK_snd, threeColZK_snd]⟩

end RelativisticZK205.ThreeCol


namespace RelativisticZK205.ThreeCol

theorem map_uniform_transfer {Ω β : Type} [Fintype Ω] [Nonempty Ω] (Φ : Ω ≃ Ω) (f : Ω → β)
    (T : β → β) (hT : Function.Injective T) (h : ∀ ω, f (Φ ω) = T (f ω)) (x : β) :
    ((PMF.uniformOfFintype Ω).map f) (T x) = ((PMF.uniformOfFintype Ω).map f) x := by
  have hinv : ((PMF.uniformOfFintype Ω).map f).map T = (PMF.uniformOfFintype Ω).map f := by
    rw [PMF.map_comp]
    have : T ∘ f = f ∘ Φ := funext fun ω => (h ω).symm
    rw [this, ← PMF.map_comp, uniform_map_equiv]
  calc ((PMF.uniformOfFintype Ω).map f) (T x)
      = (((PMF.uniformOfFintype Ω).map f).map T) (T x) := by rw [hinv]
    _ = ((PMF.uniformOfFintype Ω).map f) x := map_apply_injective _ T hT x

/-- The affine permutation `z ↦ α z + β` of `𝔽₃` (`α² = 1`). -/
def affPerm (α β : ZMod 3) (hα : α * α = 1) : Equiv.Perm (ZMod 3) where
  toFun z := α * z + β
  invFun z := α * (z - β)
  left_inv z := by
    simp only [add_sub_cancel_right, ← mul_assoc, hα, one_mul]
  right_inv z := by
    simp only [← mul_assoc, hα, one_mul, sub_add_cancel]

/-- The coin bijection `(Π, ℓ) ↦ (A ∘ Π, α ℓ + s)`. -/
def coinMap {n : ℕ} (α β : ZMod 3) (hα : α * α = 1) (s : Fin n → ZMod 3) :
    ProverCoins n ≃ ProverCoins n :=
  Equiv.prodCongr (Equiv.mulLeft (affPerm α β hα))
    { toFun := fun w k => α * w k + s k
      invFun := fun w k => α * (w k - s k)
      left_inv := fun w => by
        funext k; simp only [add_sub_cancel_right, ← mul_assoc, hα, one_mul]
      right_inv := fun w => by
        funext k; simp only [← mul_assoc, hα, one_mul, sub_add_cancel] }

/-- The shift `δ` applied to a coordinate with vertex `k` and bit `ρ`. -/
def shiftOf {n : ℕ} (β : ZMod 3) (s : Fin n → ZMod 3) (k : Fin n) (ρ : Bool) : ZMod 3 :=
  if ρ then β - s k else s k

theorem ell_coinMap {n : ℕ} (c : Fin n → ZMod 3) (α β : ZMod 3) (hα : α * α = 1)
    (s : Fin n → ZMod 3) (ω : ProverCoins n) (k : Fin n) (ρ : Bool) :
    ell c (coinMap α β hα s ω) k ρ = α * ell c ω k ρ + shiftOf β s k ρ := by
  cases ρ <;> simp [ell, coinMap, affPerm, shiftOf, Equiv.Perm.mul_apply] <;> ring

/-- The four replies to two queries, as one element of `ℤ₃² × ℤ₃²`. -/
def outcome {n : ℕ} (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (ω : ProverCoins n) :
    ColzkOut × ColzkOut :=
  ((ell c ω (labelOf false q₁) q₁.2.2, ell c ω (labelOf true q₁) q₁.2.2),
   (ell c ω (labelOf false q₂) q₂.2.2, ell c ω (labelOf true q₂) q₂.2.2))

theorem sel_outcome₁ {n : ℕ} (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (ω : ProverCoins n)
    (u : Bool) : sel (outcome c q₁ q₂ ω).1 u = ell c ω (labelOf u q₁) q₁.2.2 := by
  cases u <;> rfl

theorem sel_outcome₂ {n : ℕ} (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (ω : ProverCoins n)
    (v : Bool) : sel (outcome c q₁ q₂ ω).2 v = ell c ω (labelOf v q₂) q₂.2.2 := by
  cases v <;> rfl

theorem ell_add_ell {n : ℕ} (c : Fin n → ZMod 3) (ω : ProverCoins n) (k : Fin n) (r r' : Bool)
    (h : xor r r' = true) : ell c ω k r + ell c ω k r' = ω.1 (c k) := by
  cases r <;> cases r' <;> simp_all [ell]

theorem outcome_mem {n : ℕ} (c : Fin n → ZMod 3) (q₁ q₂ : Query n)
    (hcol : c (labelOf false q₁) ≠ c (labelOf true q₁)) (ω : ProverCoins n) :
    outcome c q₁ q₂ ω ∈ colzkSolutions (matchPat q₁ q₂) (xor q₁.2.2 q₂.2.2) := by
  simp only [colzkSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
  intro u v
  rw [sel_outcome₁, sel_outcome₂, sel_outcome₁, sel_outcome₂]
  constructor
  · intro hs hm
    simp only [matchPat, decide_eq_true_eq] at hm
    have : q₁.2.2 = q₂.2.2 := by
      cases h1 : q₁.2.2 <;> cases h2 : q₂.2.2 <;> simp_all
    rw [hm, this]
  · intro hs hm hm'
    simp only [matchPat, decide_eq_true_eq] at hm hm'
    rw [← hm, ← hm', ell_add_ell c ω _ _ _ hs, ell_add_ell c ω _ _ _ hs]
    intro heq
    have := ω.1.injective heq
    cases u
    · exact hcol this
    · exact hcol this.symm

/-- The outcome transformation induced by `coinMap α β s`. -/
def Tmap {n : ℕ} (α β : ZMod 3) (s : Fin n → ZMod 3) (q₁ q₂ : Query n)
    (x : ColzkOut × ColzkOut) : ColzkOut × ColzkOut :=
  ((α * x.1.1 + shiftOf β s (labelOf false q₁) q₁.2.2,
    α * x.1.2 + shiftOf β s (labelOf true q₁) q₁.2.2),
   (α * x.2.1 + shiftOf β s (labelOf false q₂) q₂.2.2,
    α * x.2.2 + shiftOf β s (labelOf true q₂) q₂.2.2))

theorem outcome_coinMap {n : ℕ} (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (α β : ZMod 3)
    (hα : α * α = 1) (s : Fin n → ZMod 3) (ω : ProverCoins n) :
    outcome c q₁ q₂ (coinMap α β hα s ω) = Tmap α β s q₁ q₂ (outcome c q₁ q₂ ω) := by
  simp only [outcome, Tmap, ell_coinMap]

theorem Tmap_injective {n : ℕ} (α β : ZMod 3) (hα : α * α = 1) (s : Fin n → ZMod 3)
    (q₁ q₂ : Query n) : Function.Injective (Tmap α β s q₁ q₂) := by
  have key : ∀ a b d : ZMod 3, α * a + d = α * b + d → a = b := by
    intro a b d h
    have h' : α * a = α * b := add_right_cancel h
    calc a = α * (α * a) := by rw [← mul_assoc, hα, one_mul]
      _ = α * (α * b) := by rw [h']
      _ = b := by rw [← mul_assoc, hα, one_mul]
  rintro ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ h
  simp only [Tmap, Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := h
  rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3]

/-- The value the shift function must take at a coordinate. -/
def dval (α β xa ya : ZMod 3) (ρ : Bool) : ZMod 3 := if ρ then β - (ya - α * xa) else ya - α * xa

theorem dval_spec (α β xa ya : ZMod 3) (ρ : Bool) :
    α * xa + (if ρ then β - dval α β xa ya ρ else dval α β xa ya ρ) = ya := by
  cases ρ <;> simp [dval]

theorem dval_cross (α β xa ya xb yb : ZMod 3) (r : Bool)
    (h : α * (xa + xb) + β = ya + yb) : dval α β xa ya r = dval α β xb yb (!r) := by
  cases r <;> simp [dval] <;> first | linear_combination h | linear_combination -h

set_option maxRecDepth 10000 in
theorem match_cases_aux : ∀ b00 b01 b10 b11 u0 v0 u v : Bool, ValidPattern (mkPat b00 b01 b10 b11) →
    mkPat b00 b01 b10 b11 u0 v0 = true → mkPat b00 b01 b10 b11 u v = true →
    (u = u0 ∧ v = v0) ∨ (u = !u0 ∧ v = !v0) := by
  decide

theorem match_cases (m : Bool → Bool → Bool) (hm : ValidPattern m) (u0 v0 u v : Bool)
    (h0 : m u0 v0 = true) (h : m u v = true) : (u = u0 ∧ v = v0) ∨ (u = !u0 ∧ v = !v0) := by
  rw [eq_mkPat m] at hm h0 h
  exact match_cases_aux _ _ _ _ _ _ _ _ hm h0 h

theorem aff2 : ∀ p q p' q' : ZMod 3, p ≠ q → p' ≠ q' →
    ∃ α β : ZMod 3, α * α = 1 ∧ α * p + β = p' ∧ α * q + β = q' := by
  decide

theorem ab_exists (m : Bool → Bool → Bool) (hm : ValidPattern m) (x y : ColzkOut × ColzkOut)
    (hx : x ∈ colzkSolutions m true) (hy : y ∈ colzkSolutions m true) :
    ∃ α β : ZMod 3, α * α = 1 ∧ ∀ u v, m u v = true →
      α * (sel x.1 u + sel x.2 v) + β = sel y.1 u + sel y.2 v := by
  simp only [colzkSolutions, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_cases h0 : ∃ u0 v0, m u0 v0 = true
  · obtain ⟨u0, v0, h0⟩ := h0
    by_cases h1 : m (!u0) (!v0) = true
    · obtain ⟨α, β, hα, hp, hq⟩ := aff2 _ _ _ _ ((hx u0 v0).2 rfl h0 h1) ((hy u0 v0).2 rfl h0 h1)
      refine ⟨α, β, hα, fun u v huv => ?_⟩
      rcases match_cases m hm u0 v0 u v h0 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · exact hq
    · refine ⟨1, (sel y.1 u0 + sel y.2 v0) - (sel x.1 u0 + sel x.2 v0), by decide,
        fun u v huv => ?_⟩
      rcases match_cases m hm u0 v0 u v h0 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · ring
      · exact absurd huv h1
  · push Not at h0
    exact ⟨1, 0, by decide, fun u v huv => absurd huv (by simp [h0 u v])⟩


theorem exists_shift {n : ℕ} (q₁ q₂ : Query n) (h₁ : q₁.1 ≠ q₁.2.1) (h₂ : q₂.1 ≠ q₂.2.1)
    (D₁ D₂ : Bool → ZMod 3) (hcons : ∀ u v, matchPat q₁ q₂ u v = true → D₁ u = D₂ v) :
    ∃ s : Fin n → ZMod 3, (∀ u, s (labelOf u q₁) = D₁ u) ∧ (∀ v, s (labelOf v q₂) = D₂ v) := by
  classical
  refine ⟨fun k => if k = labelOf false q₁ then D₁ false else if k = labelOf true q₁ then D₁ true
    else if k = labelOf false q₂ then D₂ false else D₂ true, ?_, ?_⟩
  · intro u
    cases u
    · simp
    · have : labelOf true q₁ ≠ labelOf false q₁ := fun h => h₁ h.symm
      simp [this]
  · intro v
    by_cases e0 : labelOf v q₂ = labelOf false q₁
    · simp only [e0, if_true]
      exact hcons false v (by simp [matchPat, e0])
    by_cases e1 : labelOf v q₂ = labelOf true q₁
    · have : labelOf true q₁ ≠ labelOf false q₁ := fun h => h₁ h.symm
      simp only [e1, this, if_true, if_false]
      exact hcons true v (by simp [matchPat, e1])
    simp only [e0, e1, if_false]
    cases v
    · simp
    · have : labelOf true q₂ ≠ labelOf false q₂ := fun h => h₂ h.symm
      simp [this]

theorem Tmap_eq_of {n : ℕ} (α β : ZMod 3) (s : Fin n → ZMod 3) (q₁ q₂ : Query n)
    (x y : ColzkOut × ColzkOut)
    (hs₁ : ∀ u, s (labelOf u q₁) = dval α β (sel x.1 u) (sel y.1 u) q₁.2.2)
    (hs₂ : ∀ v, s (labelOf v q₂) = dval α β (sel x.2 v) (sel y.2 v) q₂.2.2) :
    Tmap α β s q₁ q₂ x = y := by
  obtain ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩ := x
  obtain ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩ := y
  simp only [Tmap, shiftOf, hs₁, hs₂]
  simp only [sel, Bool.false_eq_true, if_false, if_true, dval_spec]

theorem trans_exists {n : ℕ} (q₁ q₂ : Query n) (h₁ : q₁.1 ≠ q₁.2.1) (h₂ : q₂.1 ≠ q₂.2.1)
    (x y : ColzkOut × ColzkOut)
    (hx : x ∈ colzkSolutions (matchPat q₁ q₂) (xor q₁.2.2 q₂.2.2))
    (hy : y ∈ colzkSolutions (matchPat q₁ q₂) (xor q₁.2.2 q₂.2.2)) :
    ∃ (α β : ZMod 3) (s : Fin n → ZMod 3) (hα : α * α = 1), Tmap α β s q₁ q₂ x = y := by
  have hm := validPattern_matchPat q₁ q₂ h₁ h₂
  have key : ∃ α β : ZMod 3, α * α = 1 ∧ ∀ u v, matchPat q₁ q₂ u v = true →
      dval α β (sel x.1 u) (sel y.1 u) q₁.2.2 = dval α β (sel x.2 v) (sel y.2 v) q₂.2.2 := by
    cases hs : xor q₁.2.2 q₂.2.2
    · rw [hs] at hx hy
      have hr : q₂.2.2 = q₁.2.2 := by
        cases h1 : q₁.2.2 <;> cases h2 : q₂.2.2 <;> simp_all
      simp only [colzkSolutions, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      refine ⟨1, 0, by decide, fun u v huv => ?_⟩
      rw [hr, (hx u v).1 rfl huv, (hy u v).1 rfl huv]
    · rw [hs] at hx hy
      have hr : q₂.2.2 = !q₁.2.2 := by
        cases h1 : q₁.2.2 <;> cases h2 : q₂.2.2 <;> simp_all
      obtain ⟨α, β, hα, hab⟩ := ab_exists _ hm x y hx hy
      refine ⟨α, β, hα, fun u v huv => ?_⟩
      rw [hr]
      exact dval_cross _ _ _ _ _ _ _ (hab u v huv)
  obtain ⟨α, β, hα, hcons⟩ := key
  obtain ⟨s, hs₁, hs₂⟩ := exists_shift q₁ q₂ h₁ h₂ _ _ hcons
  exact ⟨α, β, s, hα, Tmap_eq_of α β s q₁ q₂ x y hs₁ hs₂⟩

theorem real_outcome_uniform {n : ℕ} (c : Fin n → ZMod 3) (q₁ q₂ : Query n)
    (h₁ : q₁.1 ≠ q₁.2.1) (h₂ : q₂.1 ≠ q₂.2.1)
    (hcol : c (labelOf false q₁) ≠ c (labelOf true q₁)) :
    (PMF.uniformOfFintype (ProverCoins n)).map (outcome c q₁ q₂) =
      PMF.uniformOfFinset (colzkSolutions (matchPat q₁ q₂) (xor q₁.2.2 q₂.2.2))
        (colzkSolutions_nonempty _ _) := by
  apply pmf_eq_uniformOfFinset
  · intro x hx
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨ω, -, rfl⟩
    exact hx (outcome_mem c q₁ q₂ hcol ω)
  · intro x hx y hy
    obtain ⟨α, β, s, hα, hT⟩ := trans_exists q₁ q₂ h₁ h₂ x y hx hy
    rw [← hT]
    exact (map_uniform_transfer (coinMap α β hα s) _ _ (Tmap_injective α β hα s q₁ q₂)
      (outcome_coinMap c q₁ q₂ α β hα s) x).symm

end RelativisticZK205.ThreeCol


namespace RelativisticZK205.ThreeCol

theorem bind_eq_of_support {α β : Type} (p : PMF α) (f : α → PMF β) (q : PMF β)
    (h : ∀ a ∈ p.support, f a = q) : p.bind f = q := by
  rw [← PMF.bind_const p q]
  ext x
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).2 ha)]

theorem outcome_self_eq {n : ℕ} (c : Fin n → ZMod 3) (q : Query n) (ω : ProverCoins n) :
    outcome c q q ω = ((outcome c q q ω).1, (outcome c q q ω).1) := rfl

/-- A single non-aborting reply of the real provers is uniform on `ℤ₃²` (no properness needed). -/
theorem real_reply_uniform {n : ℕ} (c : Fin n → ZMod 3) (q : Query n) (h : q.1 ≠ q.2.1) :
    (PMF.uniformOfFintype (ProverCoins n)).map (fun ω => (outcome c q q ω).1) =
      PMF.uniformOfFintype ColzkOut := by
  apply pmf_eq_uniformOfFinset _ Finset.univ Finset.univ_nonempty
  · intro x hx; exact absurd (Finset.mem_univ x) hx
  · intro x _ y _
    have hcons : ∀ u v, matchPat q q u v = true →
        dval 1 0 (sel x u) (sel y u) q.2.2 = dval 1 0 (sel x v) (sel y v) q.2.2 := by
      intro u v huv
      have : u = v := by
        simp only [matchPat, decide_eq_true_eq] at huv
        cases u <;> cases v <;> simp_all [labelOf] <;> first | exact absurd huv h | exact absurd huv.symm h
      rw [this]
    obtain ⟨s, hs₁, hs₂⟩ := exists_shift q q h h _ _ hcons
    have hT : Tmap 1 0 s q q (x, x) = (y, y) := Tmap_eq_of 1 0 s q q (x, x) (y, y) hs₁ hs₂
    have hinj : Function.Injective (fun z : ColzkOut => (Tmap 1 0 s q q (z, z)).1) := by
      intro z z' hz
      have h2 : Tmap 1 0 s q q (z, z) = Tmap 1 0 s q q (z', z') := by
        simp only [Tmap] at hz ⊢; rw [hz]
      have := Tmap_injective 1 0 (one_mul 1) s q q h2
      exact (Prod.mk.inj this).1
    have := map_uniform_transfer (coinMap 1 0 (one_mul 1) s) (fun ω => (outcome c q q ω).1)
      (fun z : ColzkOut => (Tmap 1 0 s q q (z, z)).1) hinj
      (fun ω => by
        show (outcome c q q (coinMap 1 0 _ s ω)).1 = _
        rw [outcome_coinMap]; rfl) x
    rw [← this]
    simp only [hT]

theorem threeColZK_congr (a b a' b' : ColzkIn)
    (hm : ∀ u v, xor (a.1 u v) (b.1 u v) = xor (a'.1 u v) (b'.1 u v))
    (hs : xor a.2 b.2 = xor a'.2 b'.2) : threeColZK a b = threeColZK a' b' := by
  unfold threeColZK
  have : (fun u v => xor (a.1 u v) (b.1 u v)) = fun u v => xor (a'.1 u v) (b'.1 u v) :=
    funext fun u => funext fun v => hm u v
  simp only [this, hs]

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem colzkStep_exec (s t : SimState n) :
    (colzkStepW G).exec s t =
      (threeColZK (if IsValid G s.1 then (s.2, s.1.2.2) else (fun _ _ => false, false))
          (if IsValid G t.1 then (t.2, t.1.2.2) else (fun _ _ => false, false))).map
        fun l => (if IsValid G s.1 then some l.1 else none,
          if IsValid G t.1 then some l.2 else none) := by
  unfold colzkStepW
  erw [Wiring.exec_call]
  rw [← PMF.bind_pure_comp]
  congr 1; funext o
  erw [Wiring.exec_done]
  rfl

theorem simChannel_eq_bind (q₁ q₂ : Query n) :
    simChannel G q₁ q₂ = (preprocess G q₁ q₂).bind fun p => (colzkStepW G).exec p.1 p.2 := by
  unfold simChannel simWiring preprocess
  rw [Wiring.exec_comp]

theorem realChannel_valid_valid (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (h₁ : IsValid G q₁)
    (h₂ : IsValid G q₂) :
    realChannel G c q₁ q₂ = ((PMF.uniformOfFintype (ProverCoins n)).map (outcome c q₁ q₂)).map
      fun l => (some l.1, some l.2) := by
  unfold realChannel
  rw [PMF.map_comp]
  congr 1; funext ω
  simp [proverReply, h₁, h₂, outcome, labelOf]

theorem real_answers' (c : Fin n → ZMod 3) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (q₁ q₂ : Query n) (h₁ : IsValid G q₁) (h₂ : IsValid G q₂) :
    realChannel G c q₁ q₂ =
      (threeColZK (matchPat q₁ q₂, q₁.2.2) (fun _ _ => false, q₂.2.2)).map
        fun l => (some l.1, some l.2) := by
  rw [realChannel_valid_valid G c q₁ q₂ h₁ h₂,
    real_outcome_uniform c q₁ q₂ h₁.ne h₂.ne (hc _ _ h₁.2)]
  congr 1
  unfold threeColZK
  simp only [Bool.xor_false]
  have hv : ValidPattern fun u v => matchPat q₁ q₂ u v := validPattern_matchPat q₁ q₂ h₁.ne h₂.ne
  rw [if_pos hv]

theorem sim_valid_valid (q₁ q₂ : Query n) (h₁ : IsValid G q₁) (h₂ : IsValid G q₂) :
    simChannel G q₁ q₂ =
      (threeColZK (matchPat q₁ q₂, q₁.2.2) (fun _ _ => false, q₂.2.2)).map
        fun l => (some l.1, some l.2) := by
  rw [simChannel_eq_bind]
  apply bind_eq_of_support
  intro p hp
  obtain ⟨e1, e2, hx⟩ := preprocess_support G q₁ q₂ p hp
  rw [colzkStep_exec, e1, e2]
  simp only [h₁, h₂, if_true]
  congr 1
  apply threeColZK_congr
  · intro u v; rw [hx h₁ h₂ u v]; simp [matchPat]
  · simp

theorem real_valid_invalid (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (h₁ : IsValid G q₁)
    (h₂ : ¬ IsValid G q₂) :
    realChannel G c q₁ q₂ = (PMF.uniformOfFintype ColzkOut).map fun l => (some l, none) := by
  rw [← real_reply_uniform c q₁ h₁.ne, PMF.map_comp]
  unfold realChannel
  congr 1; funext ω
  simp [proverReply, h₁, h₂, outcome, labelOf]

theorem real_invalid_valid (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (h₁ : ¬ IsValid G q₁)
    (h₂ : IsValid G q₂) :
    realChannel G c q₁ q₂ = (PMF.uniformOfFintype ColzkOut).map fun l => (none, some l) := by
  rw [← real_reply_uniform c q₂ h₂.ne, PMF.map_comp]
  unfold realChannel
  congr 1; funext ω
  simp [proverReply, h₁, h₂, outcome, labelOf]

theorem real_invalid_invalid (c : Fin n → ZMod 3) (q₁ q₂ : Query n) (h₁ : ¬ IsValid G q₁)
    (h₂ : ¬ IsValid G q₂) : realChannel G c q₁ q₂ = PMF.pure (none, none) := by
  unfold realChannel
  have : (fun ω : ProverCoins n => (proverReply G c ω q₁, proverReply G c ω q₂)) =
      fun _ => (none, none) := by
    funext ω; simp [proverReply, h₁, h₂]
  rw [this]
  exact PMF.map_const _ _

theorem sim_valid_invalid (q₁ q₂ : Query n) (h₁ : IsValid G q₁) (h₂ : ¬ IsValid G q₂) :
    simChannel G q₁ q₂ = (PMF.uniformOfFintype ColzkOut).map fun l => (some l, none) := by
  rw [simChannel_eq_bind]
  apply bind_eq_of_support
  intro p hp
  obtain ⟨e1, e2, -⟩ := preprocess_support G q₁ q₂ p hp
  rw [colzkStep_exec, e1, e2]
  simp only [h₁, h₂, if_true, if_false]
  rw [← threeColZK_fst _ (fun _ _ => false, false), PMF.map_comp]
  rfl

theorem sim_invalid_valid (q₁ q₂ : Query n) (h₁ : ¬ IsValid G q₁) (h₂ : IsValid G q₂) :
    simChannel G q₁ q₂ = (PMF.uniformOfFintype ColzkOut).map fun l => (none, some l) := by
  rw [simChannel_eq_bind]
  apply bind_eq_of_support
  intro p hp
  obtain ⟨e1, e2, -⟩ := preprocess_support G q₁ q₂ p hp
  rw [colzkStep_exec, e1, e2]
  simp only [h₁, h₂, if_true, if_false]
  rw [← threeColZK_snd (fun _ _ => false, false), PMF.map_comp]
  rfl

theorem sim_invalid_invalid (q₁ q₂ : Query n) (h₁ : ¬ IsValid G q₁) (h₂ : ¬ IsValid G q₂) :
    simChannel G q₁ q₂ = PMF.pure (none, none) := by
  rw [simChannel_eq_bind]
  apply bind_eq_of_support
  intro p hp
  obtain ⟨e1, e2, -⟩ := preprocess_support G q₁ q₂ p hp
  rw [colzkStep_exec, e1, e2]
  simp only [h₁, h₂, if_false]
  exact PMF.map_const _ _

theorem invalid_query_abort' (c : Fin n → ZMod 3) (q₁ q₂ : Query n)
    (h : ¬ IsValid G q₁ ∨ ¬ IsValid G q₂) : simChannel G q₁ q₂ = realChannel G c q₁ q₂ := by
  by_cases h₁ : IsValid G q₁ <;> by_cases h₂ : IsValid G q₂
  · exact absurd h (by simp [h₁, h₂])
  · rw [sim_valid_invalid G q₁ q₂ h₁ h₂, real_valid_invalid G c q₁ q₂ h₁ h₂]
  · rw [sim_invalid_valid G q₁ q₂ h₁ h₂, real_invalid_valid G c q₁ q₂ h₁ h₂]
  · rw [sim_invalid_invalid G q₁ q₂ h₁ h₂, real_invalid_invalid G c q₁ q₂ h₁ h₂]

theorem response_channels_identical' (c : Fin n → ZMod 3) (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    ∀ q₁ q₂ : Query n, simChannel G q₁ q₂ = realChannel G c q₁ q₂ := by
  intro q₁ q₂
  by_cases h₁ : IsValid G q₁
  · by_cases h₂ : IsValid G q₂
    · rw [sim_valid_valid G q₁ q₂ h₁ h₂, real_answers' G c hc q₁ q₂ h₁ h₂]
    · exact invalid_query_abort' G c q₁ q₂ (Or.inr h₂)
  · exact invalid_query_abort' G c q₁ q₂ (Or.inl h₁)

end

end RelativisticZK205.ThreeCol


namespace RelativisticZK205.ThreeCol

theorem prBox_ns' : IsNoSignalling prBox := by
  have hf : ∀ a b : Bool, (prBox a b).map Prod.fst = PMF.uniformOfFintype Bool := by
    intro a b
    apply map_uniformOfFinset_eq_uniform
    revert a b; decide
  have hs : ∀ a b : Bool, (prBox a b).map Prod.snd = PMF.uniformOfFintype Bool := by
    intro a b
    apply map_uniformOfFinset_eq_uniform
    revert a b; decide
  exact ⟨fun a b b' => by rw [hf, hf], fun a a' b => by rw [hs, hs]⟩

theorem realChannel_ns {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → ZMod 3) : IsNoSignalling (realChannel G c) := by
  refine ⟨fun a b b' => ?_, fun a a' b => ?_⟩
  · unfold realChannel; rw [PMF.map_comp, PMF.map_comp]; rfl
  · unfold realChannel; rw [PMF.map_comp, PMF.map_comp]; rfl

theorem theorem_1' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → ZMod 3) (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    IsNoSignalling prBox ∧ IsNoSignalling threeColZK ∧ IsNoSignalling (simChannel G) ∧
    (∀ q₁ q₂ : Query n, simChannel G q₁ q₂ = realChannel G c q₁ q₂) ∧
    ∀ (Aux State O : Type) (V : Verifier Aux State (Query n) Reply O) (a₁ a₂ : Aux),
      V.run (simChannel G) a₁ a₂ = V.run (realChannel G c) a₁ a₂ := by
  have hEq : simChannel G = realChannel G c :=
    funext fun q₁ => funext fun q₂ => response_channels_identical' G c hc q₁ q₂
  refine ⟨prBox_ns', threeColZK_ns'.2.2, ?_, response_channels_identical' G c hc, ?_⟩
  · rw [hEq]; exact realChannel_ns G c
  · intro Aux State O V a₁ a₂; rw [hEq]

end RelativisticZK205.ThreeCol


open RelativisticZK205.ThreeCol in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → ZMod 3) (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    IsNoSignalling prBox ∧ IsNoSignalling threeColZK ∧ IsNoSignalling (simChannel G) ∧
    (∀ q₁ q₂ : Query n, simChannel G q₁ q₂ = realChannel G c q₁ q₂) ∧
    ∀ (Aux State O : Type) (V : Verifier Aux State (Query n) Reply O) (a₁ a₂ : Aux),
      V.run (simChannel G) a₁ a₂ = V.run (realChannel G c) a₁ a₂ :=
  theorem_1' G c hc
