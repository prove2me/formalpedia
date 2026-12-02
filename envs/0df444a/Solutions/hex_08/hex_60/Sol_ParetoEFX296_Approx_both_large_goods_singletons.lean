-- Prove2me | solution 1 for ParetoEFX296.Approx.both_large_goods_singletons
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:26.219952+00:00
-- url     : https://prove2.me/submissions/39f3ef45-e921-4573-85fc-6d867056ddfd

import Definitions.hex_bf.hex_f2.Def_ParetoEFX296_Approx_Instance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

-- P034Base.lean
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ParetoEFX296.Approx.P034
open ParetoEFX296.Approx

def slope : Agent → Good → Nat
  | .one, .x => 3 | .one, .y => 2
  | .one, .a | .one, .b | .one, .e => 1
  | .two, .x => 2 | .two, .y => 3
  | .two, .b | .two, .c | .two, .e => 1
  | .three, .x => 3 | .three, .y => 2
  | .three, .c | .three, .d | .three, .e => 1
  | .four, .x => 2 | .four, .y => 3
  | .four, .a | .four, .d | .four, .e => 1
  | _, _ => 0

def constant : Agent → Good → Nat
  | .one, .y | .one, .p => 2
  | .one, .c | .one, .d | .one, .q => 1
  | .two, .x | .two, .q => 2
  | .two, .a | .two, .d | .two, .p => 1
  | .three, .y | .three, .p => 2
  | .three, .a | .three, .b | .three, .q => 1
  | .four, .x | .four, .q => 2
  | .four, .b | .four, .c | .four, .p => 1
  | _, _ => 0

def base (i : Agent) (g : Good) : Nat := 6 * slope i g + constant i g

def coeffValue (v : Agent → Good → Nat) (A : Allocation Agent Good)
    (i j : Agent) : Nat :=
  (if A .x = j then v i .x else 0) +
  (if A .y = j then v i .y else 0) +
  (if A .a = j then v i .a else 0) +
  (if A .b = j then v i .b else 0) +
  (if A .c = j then v i .c else 0) +
  (if A .d = j then v i .d else 0) +
  (if A .e = j then v i .e else 0) +
  (if A .p = j then v i .p else 0) +
  (if A .q = j then v i .q else 0)

def obstruct (A : Allocation Agent Good) (i : Agent) (g : Good) : Bool :=
  let j := A g
  let a := coeffValue slope A i i
  let b := coeffValue base A i i
  let c := coeffValue slope A i j - slope i g
  let d := coeffValue base A i j - base i g
  decide (i ≠ j ∧ 0 < d ∧ 3*a ≤ 2*c ∧ 3*b+18*a ≤ 2*d+15*c ∧ 18*b ≤ 15*d)

def agents : List Agent := [.one,.two,.three,.four]
def goods : List Good := [.x,.y,.a,.b,.c,.d,.e,.p,.q]

def obstructed (A : Allocation Agent Good) : Bool :=
  agents.any fun i => goods.any fun g => obstruct A i g

def alloc (x y a b c d e p q : Agent) : Allocation Agent Good
  | .x => x | .y => y | .a => a | .b => b | .c => c | .d => d
  | .e => e | .p => p | .q => q

def dominators : List (Allocation Agent Good) := [
  alloc .one .three .four .two .two .four .two .three .four,
  alloc .one .three .four .two .two .four .four .three .two,
  alloc .four .two .one .one .three .three .one .three .four,
  alloc .four .two .one .one .three .three .three .one .four,
  alloc .three .one .four .two .two .four .two .one .four,
  alloc .three .one .four .two .two .four .four .one .two,
  alloc .two .four .one .one .three .three .one .three .two,
  alloc .two .four .one .one .three .three .three .one .two,
  alloc .one .two .four .two .three .four .three .three .four,
  alloc .one .four .four .two .two .three .three .three .two,
  alloc .one .two .four .one .three .three .four .three .four,
  alloc .three .two .one .one .three .four .four .one .four,
  alloc .three .two .four .one .two .four .one .one .four,
  alloc .three .four .one .two .two .four .one .one .two,
  alloc .one .four .one .two .three .three .two .three .two,
  alloc .three .four .one .one .two .three .two .one .two
]

def dominates (A B : Allocation Agent Good) : Bool :=
  (agents.all fun i => decide (coeffValue slope A i i ≤ coeffValue slope B i i ∧
    coeffValue base A i i ≤ coeffValue base B i i)) &&
  (agents.any fun i => decide (coeffValue base A i i < coeffValue base B i i))

def covered (A : Allocation Agent Good) : Bool :=
  obstructed A || dominators.any (dominates A)


end ParetoEFX296.Approx.P034

-- P034Bridge.lean
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ParetoEFX296.Approx.P034
open ParetoEFX296.Approx

lemma coefficient_identity (K : ℕ) (i : Agent) (g : Good) :
    inst K i g = (slope i g : ℝ) * ((K : ℝ) - 6) + (base i g : ℝ) := by
  cases i <;> cases g <;> norm_num [inst, slope, base, constant] <;> ring

lemma coeffValue_eq_sum (v : Agent → Good → Nat) (A : Allocation Agent Good)
    (i j : Agent) : coeffValue v A i j = ∑ g ∈ bundle A j, v i g := by
  have h : (Finset.univ : Finset Good) = {.x,.y,.a,.b,.c,.d,.e,.p,.q} := rfl
  simp [bundle, Finset.sum_filter, h, coeffValue, add_assoc]

lemma value_identity (K : ℕ) (A : Allocation Agent Good) (i j : Agent) :
    value (inst K) i (bundle A j) =
    (coeffValue slope A i j : ℝ) * ((K : ℝ) - 6) + (coeffValue base A i j : ℝ) := by
  simp only [value, coefficient_identity, Finset.sum_add_distrib,
    ← Finset.sum_mul, coeffValue_eq_sum, Nat.cast_sum]

lemma coeffValue_ge_entry (v : Agent → Good → Nat) (A : Allocation Agent Good)
    (i : Agent) (g : Good) : v i g ≤ coeffValue v A i (A g) := by
  rw [coeffValue_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [bundle])

lemma erased_value_identity (K : ℕ) (A : Allocation Agent Good) (i : Agent) (g : Good) :
    value (inst K) i ((bundle A (A g)).erase g) =
    ((coeffValue slope A i (A g) - slope i g : Nat) : ℝ) * ((K : ℝ) - 6) +
      ((coeffValue base A i (A g) - base i g : Nat) : ℝ) := by
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have hsum : value (inst K) i ((bundle A (A g)).erase g) + inst K i g =
      value (inst K) i (bundle A (A g)) := by
    exact Finset.sum_erase_add _ _ hg
  rw [value_identity, coefficient_identity] at hsum
  rw [Nat.cast_sub (coeffValue_ge_entry slope A i g),
    Nat.cast_sub (coeffValue_ge_entry base A i g)]
  linarith

lemma obstruction_algebra (K a b c d : Nat) (hK : 6 ≤ K)
    (hd : 0 < d) (h₂ : 3*a ≤ 2*c)
    (h₁ : 3*b + 18*a ≤ 2*d + 15*c) (h₀ : 18*b ≤ 15*d)
    (α : ℝ) (hα : (2 : ℝ)/3 + 1/(K:ℝ) < α) :
    (a:ℝ)*((K:ℝ)-6)+(b:ℝ) < α*((c:ℝ)*((K:ℝ)-6)+(d:ℝ)) := by
  have hKr : (6:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hKpos : (0:ℝ) < (K:ℝ) := by linarith
  have ht : (0:ℝ) ≤ (K:ℝ)-6 := by linarith
  have hdr : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have h₂r : (3:ℝ)*a ≤ 2*c := by exact_mod_cast h₂
  have h₁r : (3:ℝ)*b+18*a ≤ 2*d+15*c := by exact_mod_cast h₁
  have h₀r : (18:ℝ)*b ≤ 15*d := by exact_mod_cast h₀
  have hprod₂ := mul_nonneg (sub_nonneg.mpr h₂r) (sq_nonneg ((K:ℝ)-6))
  have hprod₁ := mul_nonneg (sub_nonneg.mpr h₁r) ht
  have hpoly : (3:ℝ)*K*((a:ℝ)*((K:ℝ)-6)+(b:ℝ)) ≤
      (2*(K:ℝ)+3)*((c:ℝ)*((K:ℝ)-6)+(d:ℝ)) := by
    nlinarith
  have hwpos : (0:ℝ) < (c:ℝ)*((K:ℝ)-6)+(d:ℝ) := by positivity
  have hx : (1:ℝ)/(K:ℝ) < α-2/3 := by linarith
  have hx' := (div_lt_iff₀ hKpos).mp hx
  have halpha : 2*(K:ℝ)+3 < 3*(K:ℝ)*α := by nlinarith
  have hm := mul_lt_mul_of_pos_right halpha hwpos
  nlinarith

lemma obstruct_sound (K : Nat) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2:ℝ)/3+1/(K:ℝ)<α) (A : Allocation Agent Good) (i : Agent) (g : Good)
    (h : obstruct A i g = true) : ¬ IsAlphaEFX (inst K) α A := by
  simp only [obstruct, decide_eq_true_eq] at h
  intro hefx
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have hle := hefx i (A g) h.1 g hg
  rw [erased_value_identity, value_identity] at hle
  exact (not_lt_of_ge hle) (obstruction_algebra K _ _ _ _ hK h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2 α hα)

lemma dominates_sound (K : Nat) (hK : 6 ≤ K) (A B : Allocation Agent Good)
    (h : dominates A B = true) : ParetoDominates (inst K) B A := by
  have hKr : (6:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have ht : (0:ℝ) ≤ (K:ℝ)-6 := by linarith
  simp only [dominates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  have hi (i : Agent) : i ∈ agents := by cases i <;> simp [agents]
  constructor
  · intro i
    have hle := h.1 i (hi i)
    rw [value_identity, value_identity]
    have hs : (coeffValue slope A i i : ℝ) ≤ coeffValue slope B i i :=
      by exact_mod_cast hle.1
    have hb : (coeffValue base A i i : ℝ) ≤ coeffValue base B i i :=
      by exact_mod_cast hle.2
    exact add_le_add (mul_le_mul_of_nonneg_right hs ht) hb
  · obtain ⟨i, _, hlt⟩ := h.2
    refine ⟨i, ?_⟩
    rw [value_identity, value_identity]
    have hs : (coeffValue slope A i i : ℝ) ≤ coeffValue slope B i i :=
      by exact_mod_cast (h.1 i (hi i)).1
    have hb : (coeffValue base A i i : ℝ) < coeffValue base B i i :=
      by exact_mod_cast hlt
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hs ht) hb

lemma covered_sound (K : Nat) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (h : covered A = true) :
    ¬ (IsAlphaEFX (inst K) α A ∧ IsParetoOptimal (inst K) A) := by
  intro ⟨hefx, hpareto⟩
  simp only [covered, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [obstructed, List.any_eq_true] at h
    obtain ⟨i, _, g, _, hg⟩ := h
    exact obstruct_sound K hK α hα A i g hg hefx
  · simp only [List.any_eq_true] at h
    obtain ⟨B, _, hB⟩ := h
    exact hpareto ⟨B, dominates_sound K hK A B hB⟩

end ParetoEFX296.Approx.P034

-- P034PartialBase.lean
set_option autoImplicit false
namespace ParetoEFX296.Approx.P034

abbrev Partial := Good → Option Agent

def Matches (M : Partial) (A : Allocation Agent Good) : Prop :=
  ∀ g i, M g = some i → A g = i

def fill (M : Partial) (i : Agent) : Allocation Agent Good :=
  fun g => (M g).getD i

def setOwner (M : Partial) (g : Good) (i : Agent) : Partial :=
  fun h => if h = g then some i else M h

def emptyPartial : Partial := fun _ => none

inductive CubeCertificate where
  | efx : Agent → Good → CubeCertificate
  | dom : Allocation Agent Good → CubeCertificate

inductive CubeTree where
  | leaf : CubeCertificate → CubeTree
  | branch : Good → CubeTree → CubeTree → CubeTree → CubeTree → CubeTree

def dominatesPartial (M : Partial) (B : Allocation Agent Good) : Bool :=
  (agents.all fun i => decide (coeffValue slope (fill M i) i i ≤ coeffValue slope B i i ∧
    coeffValue base (fill M i) i i ≤ coeffValue base B i i)) &&
  (agents.any fun i => decide (coeffValue base (fill M i) i i < coeffValue base B i i))

def validLeaf (M : Partial) : CubeCertificate → Bool
  | .efx i g => decide (M g ≠ none) && obstruct (fill M i) i g
  | .dom B => dominatesPartial M B

def validTree (M : Partial) : CubeTree → Bool
  | .leaf c => validLeaf M c
  | .branch g t₁ t₂ t₃ t₄ =>
    validTree (setOwner M g .one) t₁ && validTree (setOwner M g .two) t₂ &&
    validTree (setOwner M g .three) t₃ && validTree (setOwner M g .four) t₄

lemma matches_setOwner (M : Partial) (A : Allocation Agent Good)
    (h : Matches M A) (g : Good) : Matches (setOwner M g (A g)) A := by
  intro k i hi
  by_cases hk : k = g
  · subst k
    simpa [setOwner] using hi
  · exact h k i (by simpa [setOwner, hk] using hi)

lemma matches_empty (A : Allocation Agent Good) : Matches emptyPartial A := by
  intro g i h
  simp [emptyPartial] at h

end ParetoEFX296.Approx.P034

-- P034PartialEFX.lean
set_option autoImplicit false

namespace ParetoEFX296.Approx.P034

/-- Giving every unknown good to i contains any matching allocation's i-bundle. -/
lemma bundle_own_subset_fill (M : Partial) (A : Allocation Agent Good)
    (h : Matches M A) (i : Agent) :
    bundle A i ⊆ bundle (fill M i) i := by
  intro g hg
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  cases hm : M g with
  | none => simp [fill, hm]
  | some j =>
    have hj := h g j hm
    simpa [fill, hm] using hj.symm.trans hg

/-- A different agent's bundle in the completed partial allocation consists
only of fixed goods, hence is contained in every matching allocation. -/
lemma bundle_fill_foreign_subset (M : Partial) (A : Allocation Agent Good)
    (h : Matches M A) (i j : Agent) (hij : i ≠ j) :
    bundle (fill M i) j ⊆ bundle A j := by
  intro g hg
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  cases hm : M g with
  | none =>
    have he : i = j := by simpa [fill, hm] using hg
    exact (hij he).elim
  | some k =>
    have he : k = j := by simpa [fill, hm] using hg
    exact (h g k hm).trans he

lemma coeff_own_le_fill (v : Agent → Good → Nat) (M : Partial)
    (A : Allocation Agent Good) (h : Matches M A) (i : Agent) :
    coeffValue v A i i ≤ coeffValue v (fill M i) i i := by
  rw [coeffValue_eq_sum, coeffValue_eq_sum]
  exact Finset.sum_le_sum_of_subset (bundle_own_subset_fill M A h i)

lemma coeff_fill_foreign_le (v : Agent → Good → Nat) (M : Partial)
    (A : Allocation Agent Good) (h : Matches M A) (i j : Agent) (hij : i ≠ j) :
    coeffValue v (fill M i) i j ≤ coeffValue v A i j := by
  rw [coeffValue_eq_sum, coeffValue_eq_sum]
  exact Finset.sum_le_sum_of_subset (bundle_fill_foreign_subset M A h i j hij)

lemma obstruction_conditions_mono {a b c d a' b' c' d' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c' ≤ c) (hd : d' ≤ d)
    (h : 0 < d' ∧ 3 * a' ≤ 2 * c' ∧
      3 * b' + 18 * a' ≤ 2 * d' + 15 * c' ∧ 18 * b' ≤ 15 * d') :
    0 < d ∧ 3 * a ≤ 2 * c ∧
      3 * b + 18 * a ≤ 2 * d + 15 * c ∧ 18 * b ≤ 15 * d := by
  omega

/-- The obstruction inequalities become stronger when the envious agent's
bundle shrinks and the other bundle grows. The removed good has a fixed owner. -/
lemma partial_obstruct_transfer (M : Partial) (A : Allocation Agent Good)
    (h : Matches M A) (i : Agent) (g : Good) (hg : M g ≠ none)
    (ho : obstruct (fill M i) i g = true) : obstruct A i g = true := by
  cases hm : M g with
  | none => simp_all
  | some j =>
    have hAg : A g = j := h g j hm
    have hFg : fill M i g = j := by simp [fill, hm]
    simp only [obstruct, hFg, decide_eq_true_eq] at ho
    have ha := coeff_own_le_fill slope M A h i
    have hb := coeff_own_le_fill base M A h i
    have hc := Nat.sub_le_sub_right (coeff_fill_foreign_le slope M A h i j ho.1)
      (slope i g)
    have hd := Nat.sub_le_sub_right (coeff_fill_foreign_le base M A h i j ho.1)
      (base i g)
    simp only [obstruct, hAg, decide_eq_true_eq]
    exact ⟨ho.1, obstruction_conditions_mono ha hb hc hd ho.2⟩

lemma partial_efx_sound (K : Nat) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (M : Partial) (A : Allocation Agent Good) (h : Matches M A)
    (i : Agent) (g : Good) (hg : M g ≠ none)
    (ho : obstruct (fill M i) i g = true) : ¬ IsAlphaEFX (inst K) α A := by
  exact obstruct_sound K hK α hα A i g (partial_obstruct_transfer M A h i g hg ho)

end ParetoEFX296.Approx.P034

namespace ParetoEFX296.Approx.P034

/-- All structural consequences needed below, checked on complete allocations. -/
def Structural (A : Allocation Agent Good) : Prop :=
  A .x ≠ A .y ∧
  bundle A (A .x) = {Good.x} ∧
  bundle A (A .y) = {Good.y} ∧
  ∀ i : Agent, A .x ≠ i → A .y ≠ i → 2 ≤ (bundle A i).card

instance (A : Allocation Agent Good) : Decidable (Structural A) := by
  unfold Structural
  infer_instance

def structuralOK (M : Partial) : Bool :=
  decide ((∀ g : Good, M g ≠ none) ∧ Structural (fill M .one))

lemma structuralOK_sound (M : Partial) (A : Allocation Agent Good)
    (hm : Matches M A) (hv : structuralOK M = true) : Structural A := by
  simp only [structuralOK, decide_eq_true_eq] at hv
  have hA : A = fill M .one := by
    funext g
    cases hg : M g with
    | none => exact (hv.1 g hg).elim
    | some i => simpa [fill, hg] using hm g i hg
  rw [hA]
  exact hv.2

inductive StructuralTree where
  | ok : StructuralTree
  | efx : Agent → Good → StructuralTree
  | branch : Good → StructuralTree → StructuralTree → StructuralTree → StructuralTree → StructuralTree

def validStructuralTree (M : Partial) : StructuralTree → Bool
  | .ok => structuralOK M
  | .efx i g => decide (M g ≠ none) && obstruct (fill M i) i g
  | .branch g t₁ t₂ t₃ t₄ =>
    validStructuralTree (setOwner M g .one) t₁ &&
    validStructuralTree (setOwner M g .two) t₂ &&
    validStructuralTree (setOwner M g .three) t₃ &&
    validStructuralTree (setOwner M g .four) t₄

lemma validStructuralTree_sound (K : ℕ) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (M : Partial) (t : StructuralTree) (A : Allocation Agent Good)
    (hm : Matches M A) (hv : validStructuralTree M t = true)
    (hEFX : IsAlphaEFX (inst K) α A) : Structural A := by
  induction t generalizing M with
  | ok => exact structuralOK_sound M A hm hv
  | efx i g =>
    simp only [validStructuralTree, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact (partial_efx_sound K hK α hα M A hm i g hv.1 hv.2 hEFX).elim
  | branch g t₁ t₂ t₃ t₄ ih₁ ih₂ ih₃ ih₄ =>
    simp only [validStructuralTree, Bool.and_eq_true] at hv
    have hm' := matches_setOwner M A hm g
    cases ha : A g with
    | one => exact ih₁ _ (by simpa [ha] using hm') hv.1.1.1
    | two => exact ih₂ _ (by simpa [ha] using hm') hv.1.1.2
    | three => exact ih₃ _ (by simpa [ha] using hm') hv.1.2
    | four => exact ih₄ _ (by simpa [ha] using hm') hv.2

def sNode0 : StructuralTree := .efx .two .x
def sNode1 : StructuralTree := .efx .two .a
def sNode2 : StructuralTree := .efx .four .x
def sNode3 : StructuralTree := .efx .three .y
def sNode4 : StructuralTree := .efx .three .x
def sNode5 : StructuralTree := .branch .c sNode0 sNode4 sNode0 sNode0
def sNode6 : StructuralTree := .branch .b sNode0 sNode3 sNode5 sNode3
def sNode7 : StructuralTree := .branch .a sNode1 sNode2 sNode2 sNode6
def sNode8 : StructuralTree := .branch .c sNode0 sNode3 sNode0 sNode0
def sNode9 : StructuralTree := .branch .b sNode0 sNode8 sNode0 sNode0
def sNode10 : StructuralTree := .branch .a sNode1 sNode2 sNode2 sNode9
def sNode11 : StructuralTree := .branch .b sNode0 sNode3 sNode0 sNode0
def sNode12 : StructuralTree := .branch .b sNode0 sNode5 sNode0 sNode0
def sNode13 : StructuralTree := .branch .a sNode1 sNode11 sNode12 sNode11
def sNode14 : StructuralTree := .branch .e sNode0 sNode7 sNode10 sNode13
def sNode15 : StructuralTree := .efx .three .a
def sNode16 : StructuralTree := .efx .four .a
def sNode17 : StructuralTree := .efx .four .e
def sNode18 : StructuralTree := .efx .three .b
def sNode19 : StructuralTree := .efx .three .e
def sNode20 : StructuralTree := .efx .three .c
def sNode21 : StructuralTree := .efx .three .d
def sNode22 : StructuralTree := .branch .d sNode4 sNode21 sNode17 sNode19
def sNode23 : StructuralTree := .branch .c sNode4 sNode20 sNode22 sNode19
def sNode24 : StructuralTree := .branch .b sNode18 sNode19 sNode23 sNode19
def sNode25 : StructuralTree := .branch .a sNode15 sNode16 sNode17 sNode24
def sNode26 : StructuralTree := .branch .c sNode20 sNode3 sNode17 sNode19
def sNode27 : StructuralTree := .branch .d sNode21 sNode3 sNode17 sNode19
def sNode28 : StructuralTree := .branch .c sNode20 sNode3 sNode27 sNode19
def sNode29 : StructuralTree := .branch .b sNode18 sNode18 sNode26 sNode28
def sNode30 : StructuralTree := .branch .a sNode16 sNode15 sNode17 sNode29
def sNode31 : StructuralTree := .efx .four .b
def sNode32 : StructuralTree := .efx .four .c
def sNode33 : StructuralTree := .branch .d sNode21 sNode21 sNode16 sNode18
def sNode34 : StructuralTree := .branch .c sNode32 sNode32 sNode32 sNode33
def sNode35 : StructuralTree := .branch .b sNode31 sNode31 sNode31 sNode34
def sNode36 : StructuralTree := .branch .d sNode18 sNode18 sNode31 sNode18
def sNode37 : StructuralTree := .branch .c sNode18 sNode18 sNode36 sNode18
def sNode38 : StructuralTree := .branch .d sNode18 sNode18 sNode31 sNode15
def sNode39 : StructuralTree := .branch .c sNode20 sNode18 sNode31 sNode38
def sNode40 : StructuralTree := .branch .d sNode4 sNode20 sNode31 sNode20
def sNode41 : StructuralTree := .efx .four .d
def sNode42 : StructuralTree := .efx .three .p
def sNode43 : StructuralTree := .efx .four .p
def sNode44 : StructuralTree := .efx .three .q
def sNode45 : StructuralTree := .efx .four .q
def sNode46 : StructuralTree := .ok
def sNode47 : StructuralTree := .branch .q sNode44 sNode45 sNode46 sNode46
def sNode48 : StructuralTree := .branch .p sNode42 sNode43 sNode47 sNode47
def sNode49 : StructuralTree := .branch .d sNode41 sNode41 sNode31 sNode48
def sNode50 : StructuralTree := .branch .d sNode21 sNode21 sNode31 sNode15
def sNode51 : StructuralTree := .branch .c sNode40 sNode32 sNode49 sNode50
def sNode52 : StructuralTree := .branch .d sNode20 sNode3 sNode32 sNode20
def sNode53 : StructuralTree := .branch .d sNode21 sNode41 sNode32 sNode48
def sNode54 : StructuralTree := .branch .q sNode44 sNode45 sNode45 sNode46
def sNode55 : StructuralTree := .branch .p sNode42 sNode43 sNode43 sNode54
def sNode56 : StructuralTree := .branch .d sNode21 sNode21 sNode55 sNode15
def sNode57 : StructuralTree := .branch .c sNode20 sNode52 sNode53 sNode56
def sNode58 : StructuralTree := .branch .b sNode37 sNode39 sNode51 sNode57
def sNode59 : StructuralTree := .branch .a sNode16 sNode16 sNode35 sNode58
def sNode60 : StructuralTree := .branch .d sNode15 sNode15 sNode16 sNode15
def sNode61 : StructuralTree := .branch .c sNode15 sNode15 sNode60 sNode15
def sNode62 : StructuralTree := .branch .b sNode15 sNode15 sNode61 sNode15
def sNode63 : StructuralTree := .branch .c sNode15 sNode15 sNode16 sNode15
def sNode64 : StructuralTree := .branch .b sNode18 sNode31 sNode63 sNode61
def sNode65 : StructuralTree := .branch .c sNode18 sNode18 sNode31 sNode18
def sNode66 : StructuralTree := .branch .q sNode44 sNode44 sNode46 sNode44
def sNode67 : StructuralTree := .branch .p sNode42 sNode42 sNode66 sNode42
def sNode68 : StructuralTree := .branch .d sNode21 sNode21 sNode31 sNode67
def sNode69 : StructuralTree := .branch .d sNode4 sNode3 sNode31 sNode20
def sNode70 : StructuralTree := .branch .c sNode20 sNode20 sNode68 sNode69
def sNode71 : StructuralTree := .branch .d sNode21 sNode21 sNode32 sNode18
def sNode72 : StructuralTree := .branch .c sNode20 sNode20 sNode71 sNode18
def sNode73 : StructuralTree := .branch .b sNode37 sNode65 sNode70 sNode72
def sNode74 : StructuralTree := .branch .c sNode18 sNode18 sNode38 sNode15
def sNode75 : StructuralTree := .branch .d sNode21 sNode21 sNode48 sNode15
def sNode76 : StructuralTree := .branch .c sNode20 sNode20 sNode75 sNode15
def sNode77 : StructuralTree := .branch .b sNode18 sNode74 sNode76 sNode76
def sNode78 : StructuralTree := .branch .a sNode62 sNode64 sNode73 sNode77
def sNode79 : StructuralTree := .branch .e sNode25 sNode30 sNode59 sNode78
def sNode80 : StructuralTree := .efx .two .d
def sNode81 : StructuralTree := .efx .two .p
def sNode82 : StructuralTree := .branch .p sNode81 sNode19 sNode81 sNode19
def sNode83 : StructuralTree := .branch .d sNode80 sNode17 sNode80 sNode82
def sNode84 : StructuralTree := .efx .two .c
def sNode85 : StructuralTree := .efx .two .e
def sNode86 : StructuralTree := .branch .c sNode0 sNode83 sNode84 sNode85
def sNode87 : StructuralTree := .efx .two .b
def sNode88 : StructuralTree := .branch .b sNode0 sNode86 sNode87 sNode85
def sNode89 : StructuralTree := .branch .a sNode1 sNode17 sNode16 sNode88
def sNode90 : StructuralTree := .branch .d sNode80 sNode16 sNode80 sNode80
def sNode91 : StructuralTree := .branch .c sNode84 sNode32 sNode84 sNode90
def sNode92 : StructuralTree := .branch .b sNode31 sNode31 sNode31 sNode91
def sNode93 : StructuralTree := .branch .p sNode81 sNode18 sNode81 sNode18
def sNode94 : StructuralTree := .branch .d sNode80 sNode31 sNode80 sNode93
def sNode95 : StructuralTree := .branch .c sNode0 sNode94 sNode87 sNode87
def sNode96 : StructuralTree := .branch .p sNode81 sNode20 sNode81 sNode20
def sNode97 : StructuralTree := .branch .d sNode80 sNode31 sNode80 sNode96
def sNode98 : StructuralTree := .branch .q sNode44 sNode46 sNode45 sNode46
def sNode99 : StructuralTree := .branch .p sNode42 sNode98 sNode43 sNode98
def sNode100 : StructuralTree := .branch .d sNode41 sNode31 sNode41 sNode99
def sNode101 : StructuralTree := .efx .two .q
def sNode102 : StructuralTree := .branch .q sNode44 sNode46 sNode101 sNode46
def sNode103 : StructuralTree := .branch .p sNode42 sNode102 sNode81 sNode102
def sNode104 : StructuralTree := .branch .d sNode41 sNode31 sNode80 sNode103
def sNode105 : StructuralTree := .branch .c sNode97 sNode100 sNode32 sNode104
def sNode106 : StructuralTree := .efx .two .y
def sNode107 : StructuralTree := .branch .c sNode87 sNode31 sNode106 sNode87
def sNode108 : StructuralTree := .branch .d sNode41 sNode32 sNode80 sNode103
def sNode109 : StructuralTree := .branch .c sNode84 sNode108 sNode84 sNode1
def sNode110 : StructuralTree := .branch .b sNode95 sNode105 sNode107 sNode109
def sNode111 : StructuralTree := .branch .a sNode16 sNode92 sNode16 sNode110
def sNode112 : StructuralTree := .branch .c sNode84 sNode17 sNode106 sNode85
def sNode113 : StructuralTree := .branch .b sNode87 sNode112 sNode106 sNode85
def sNode114 : StructuralTree := .branch .a sNode16 sNode17 sNode1 sNode113
def sNode115 : StructuralTree := .branch .p sNode15 sNode15 sNode81 sNode15
def sNode116 : StructuralTree := .branch .d sNode15 sNode16 sNode80 sNode115
def sNode117 : StructuralTree := .branch .c sNode1 sNode116 sNode1 sNode1
def sNode118 : StructuralTree := .branch .b sNode1 sNode117 sNode1 sNode1
def sNode119 : StructuralTree := .branch .d sNode41 sNode31 sNode41 sNode103
def sNode120 : StructuralTree := .branch .d sNode80 sNode31 sNode80 sNode80
def sNode121 : StructuralTree := .branch .c sNode84 sNode119 sNode84 sNode120
def sNode122 : StructuralTree := .branch .d sNode80 sNode32 sNode80 sNode80
def sNode123 : StructuralTree := .branch .c sNode0 sNode122 sNode106 sNode87
def sNode124 : StructuralTree := .branch .b sNode87 sNode121 sNode87 sNode123
def sNode125 : StructuralTree := .branch .c sNode1 sNode16 sNode1 sNode1
def sNode126 : StructuralTree := .branch .b sNode1 sNode125 sNode1 sNode1
def sNode127 : StructuralTree := .branch .p sNode21 sNode21 sNode81 sNode21
def sNode128 : StructuralTree := .branch .d sNode127 sNode103 sNode80 sNode103
def sNode129 : StructuralTree := .branch .c sNode84 sNode128 sNode84 sNode1
def sNode130 : StructuralTree := .branch .b sNode87 sNode129 sNode87 sNode1
def sNode131 : StructuralTree := .branch .a sNode118 sNode124 sNode126 sNode130
def sNode132 : StructuralTree := .branch .e sNode89 sNode111 sNode114 sNode131
def sNode133 : StructuralTree := .branch .b sNode87 sNode19 sNode85 sNode87
def sNode134 : StructuralTree := .branch .c sNode0 sNode19 sNode85 sNode84
def sNode135 : StructuralTree := .branch .b sNode0 sNode134 sNode85 sNode87
def sNode136 : StructuralTree := .branch .b sNode0 sNode19 sNode1 sNode1
def sNode137 : StructuralTree := .branch .a sNode1 sNode133 sNode135 sNode136
def sNode138 : StructuralTree := .branch .c sNode1 sNode15 sNode1 sNode1
def sNode139 : StructuralTree := .branch .b sNode1 sNode15 sNode138 sNode15
def sNode140 : StructuralTree := .branch .q sNode44 sNode46 sNode46 sNode101
def sNode141 : StructuralTree := .branch .p sNode42 sNode140 sNode140 sNode81
def sNode142 : StructuralTree := .branch .d sNode21 sNode15 sNode141 sNode21
def sNode143 : StructuralTree := .branch .c sNode20 sNode15 sNode142 sNode20
def sNode144 : StructuralTree := .branch .d sNode80 sNode15 sNode80 sNode80
def sNode145 : StructuralTree := .branch .c sNode84 sNode15 sNode144 sNode84
def sNode146 : StructuralTree := .branch .c sNode87 sNode15 sNode87 sNode87
def sNode147 : StructuralTree := .branch .b sNode18 sNode143 sNode145 sNode146
def sNode148 : StructuralTree := .branch .c sNode0 sNode18 sNode87 sNode87
def sNode149 : StructuralTree := .branch .d sNode21 sNode18 sNode141 sNode80
def sNode150 : StructuralTree := .branch .c sNode20 sNode18 sNode149 sNode20
def sNode151 : StructuralTree := .branch .q sNode44 sNode44 sNode46 sNode101
def sNode152 : StructuralTree := .branch .p sNode42 sNode42 sNode151 sNode81
def sNode153 : StructuralTree := .branch .d sNode4 sNode20 sNode152 sNode80
def sNode154 : StructuralTree := .branch .c sNode84 sNode153 sNode1 sNode84
def sNode155 : StructuralTree := .branch .c sNode87 sNode18 sNode87 sNode106
def sNode156 : StructuralTree := .branch .b sNode148 sNode150 sNode154 sNode155
def sNode157 : StructuralTree := .branch .d sNode1 sNode15 sNode1 sNode1
def sNode158 : StructuralTree := .branch .c sNode15 sNode15 sNode157 sNode1
def sNode159 : StructuralTree := .branch .b sNode18 sNode158 sNode138 sNode1
def sNode160 : StructuralTree := .branch .a sNode139 sNode147 sNode156 sNode159
def sNode161 : StructuralTree := .branch .b sNode1 sNode138 sNode1 sNode1
def sNode162 : StructuralTree := .branch .q sNode101 sNode46 sNode101 sNode101
def sNode163 : StructuralTree := .branch .p sNode81 sNode162 sNode81 sNode81
def sNode164 : StructuralTree := .branch .d sNode80 sNode163 sNode80 sNode80
def sNode165 : StructuralTree := .branch .c sNode84 sNode142 sNode164 sNode84
def sNode166 : StructuralTree := .branch .c sNode0 sNode144 sNode87 sNode106
def sNode167 : StructuralTree := .branch .b sNode87 sNode165 sNode166 sNode87
def sNode168 : StructuralTree := .branch .c sNode84 sNode149 sNode1 sNode84
def sNode169 : StructuralTree := .branch .b sNode87 sNode168 sNode1 sNode87
def sNode170 : StructuralTree := .branch .c sNode1 sNode157 sNode1 sNode1
def sNode171 : StructuralTree := .branch .b sNode1 sNode170 sNode1 sNode1
def sNode172 : StructuralTree := .branch .a sNode161 sNode167 sNode169 sNode171
def sNode173 : StructuralTree := .branch .b sNode1 sNode15 sNode1 sNode106
def sNode174 : StructuralTree := .branch .c sNode84 sNode19 sNode85 sNode84
def sNode175 : StructuralTree := .branch .b sNode87 sNode174 sNode85 sNode87
def sNode176 : StructuralTree := .branch .c sNode84 sNode19 sNode85 sNode106
def sNode177 : StructuralTree := .branch .b sNode87 sNode176 sNode85 sNode106
def sNode178 : StructuralTree := .branch .a sNode173 sNode175 sNode177 sNode1
def sNode179 : StructuralTree := .branch .e sNode137 sNode160 sNode172 sNode178
def sNode180 : StructuralTree := .branch .y sNode14 sNode79 sNode132 sNode179
def sNode181 : StructuralTree := .branch .c sNode84 sNode20 sNode17 sNode19
def sNode182 : StructuralTree := .branch .d sNode80 sNode21 sNode17 sNode19
def sNode183 : StructuralTree := .branch .c sNode84 sNode20 sNode182 sNode19
def sNode184 : StructuralTree := .branch .b sNode18 sNode18 sNode181 sNode183
def sNode185 : StructuralTree := .branch .a sNode15 sNode16 sNode17 sNode184
def sNode186 : StructuralTree := .efx .one .b
def sNode187 : StructuralTree := .efx .one .c
def sNode188 : StructuralTree := .efx .one .d
def sNode189 : StructuralTree := .branch .d sNode21 sNode188 sNode17 sNode19
def sNode190 : StructuralTree := .branch .c sNode20 sNode187 sNode189 sNode19
def sNode191 : StructuralTree := .branch .b sNode19 sNode186 sNode190 sNode19
def sNode192 : StructuralTree := .branch .a sNode16 sNode15 sNode17 sNode191
def sNode193 : StructuralTree := .branch .d sNode80 sNode18 sNode31 sNode15
def sNode194 : StructuralTree := .branch .c sNode87 sNode20 sNode31 sNode193
def sNode195 : StructuralTree := .branch .d sNode18 sNode188 sNode31 sNode18
def sNode196 : StructuralTree := .branch .c sNode18 sNode187 sNode195 sNode18
def sNode197 : StructuralTree := .branch .d sNode20 sNode4 sNode31 sNode20
def sNode198 : StructuralTree := .efx .one .p
def sNode199 : StructuralTree := .efx .one .q
def sNode200 : StructuralTree := .branch .q sNode81 sNode199 sNode81 sNode81
def sNode201 : StructuralTree := .branch .q sNode101 sNode199 sNode101 sNode46
def sNode202 : StructuralTree := .branch .p sNode43 sNode198 sNode200 sNode201
def sNode203 : StructuralTree := .branch .d sNode41 sNode41 sNode31 sNode202
def sNode204 : StructuralTree := .branch .c sNode32 sNode197 sNode203 sNode50
def sNode205 : StructuralTree := .branch .d sNode80 sNode20 sNode32 sNode20
def sNode206 : StructuralTree := .branch .q sNode101 sNode199 sNode46 sNode46
def sNode207 : StructuralTree := .branch .p sNode43 sNode198 sNode206 sNode206
def sNode208 : StructuralTree := .branch .d sNode41 sNode21 sNode32 sNode207
def sNode209 : StructuralTree := .branch .q sNode101 sNode199 sNode45 sNode46
def sNode210 : StructuralTree := .branch .p sNode43 sNode198 sNode43 sNode209
def sNode211 : StructuralTree := .branch .d sNode21 sNode21 sNode210 sNode15
def sNode212 : StructuralTree := .branch .c sNode205 sNode20 sNode208 sNode211
def sNode213 : StructuralTree := .branch .b sNode194 sNode196 sNode204 sNode212
def sNode214 : StructuralTree := .branch .a sNode16 sNode16 sNode35 sNode213
def sNode215 : StructuralTree := .branch .c sNode1 sNode15 sNode16 sNode15
def sNode216 : StructuralTree := .branch .c sNode1 sNode15 sNode60 sNode15
def sNode217 : StructuralTree := .branch .b sNode31 sNode18 sNode215 sNode216
def sNode218 : StructuralTree := .efx .one .a
def sNode219 : StructuralTree := .branch .d sNode15 sNode188 sNode16 sNode15
def sNode220 : StructuralTree := .branch .c sNode15 sNode187 sNode219 sNode15
def sNode221 : StructuralTree := .branch .b sNode15 sNode218 sNode220 sNode15
def sNode222 : StructuralTree := .branch .c sNode87 sNode18 sNode31 sNode18
def sNode223 : StructuralTree := .branch .q sNode101 sNode199 sNode46 sNode44
def sNode224 : StructuralTree := .branch .p sNode42 sNode198 sNode223 sNode42
def sNode225 : StructuralTree := .branch .d sNode21 sNode21 sNode31 sNode224
def sNode226 : StructuralTree := .branch .d sNode3 sNode4 sNode31 sNode20
def sNode227 : StructuralTree := .branch .c sNode20 sNode20 sNode225 sNode226
def sNode228 : StructuralTree := .branch .b sNode222 sNode196 sNode227 sNode72
def sNode229 : StructuralTree := .branch .c sNode87 sNode18 sNode193 sNode15
def sNode230 : StructuralTree := .branch .d sNode21 sNode21 sNode207 sNode15
def sNode231 : StructuralTree := .branch .c sNode20 sNode20 sNode230 sNode15
def sNode232 : StructuralTree := .branch .q sNode101 sNode199 sNode46 sNode199
def sNode233 : StructuralTree := .branch .p sNode43 sNode198 sNode232 sNode198
def sNode234 : StructuralTree := .branch .d sNode21 sNode21 sNode233 sNode15
def sNode235 : StructuralTree := .branch .c sNode20 sNode20 sNode234 sNode15
def sNode236 : StructuralTree := .branch .b sNode229 sNode18 sNode231 sNode235
def sNode237 : StructuralTree := .branch .a sNode217 sNode221 sNode228 sNode236
def sNode238 : StructuralTree := .branch .e sNode185 sNode192 sNode214 sNode237
def sNode239 : StructuralTree := .efx .one .y
def sNode240 : StructuralTree := .efx .one .x
def sNode241 : StructuralTree := .branch .b sNode3 sNode240 sNode240 sNode240
def sNode242 : StructuralTree := .branch .a sNode2 sNode239 sNode2 sNode241
def sNode243 : StructuralTree := .branch .a sNode2 sNode240 sNode240 sNode240
def sNode244 : StructuralTree := .branch .a sNode241 sNode240 sNode240 sNode240
def sNode245 : StructuralTree := .branch .e sNode242 sNode239 sNode243 sNode244
def sNode246 : StructuralTree := .efx .four .y
def sNode247 : StructuralTree := .branch .q sNode45 sNode199 sNode101 sNode46
def sNode248 : StructuralTree := .branch .p sNode43 sNode198 sNode43 sNode247
def sNode249 : StructuralTree := .branch .d sNode16 sNode188 sNode246 sNode248
def sNode250 : StructuralTree := .branch .c sNode32 sNode32 sNode32 sNode249
def sNode251 : StructuralTree := .branch .b sNode31 sNode31 sNode31 sNode250
def sNode252 : StructuralTree := .branch .p sNode200 sNode198 sNode43 sNode201
def sNode253 : StructuralTree := .branch .d sNode31 sNode41 sNode41 sNode252
def sNode254 : StructuralTree := .branch .d sNode31 sNode187 sNode187 sNode187
def sNode255 : StructuralTree := .branch .q sNode46 sNode199 sNode101 sNode46
def sNode256 : StructuralTree := .branch .p sNode255 sNode198 sNode43 sNode255
def sNode257 : StructuralTree := .branch .d sNode31 sNode188 sNode41 sNode256
def sNode258 : StructuralTree := .branch .c sNode253 sNode254 sNode32 sNode257
def sNode259 : StructuralTree := .branch .d sNode32 sNode188 sNode188 sNode188
def sNode260 : StructuralTree := .branch .c sNode259 sNode187 sNode187 sNode187
def sNode261 : StructuralTree := .branch .b sNode258 sNode186 sNode186 sNode260
def sNode262 : StructuralTree := .branch .a sNode251 sNode16 sNode16 sNode261
def sNode263 : StructuralTree := .efx .one .e
def sNode264 : StructuralTree := .branch .a sNode17 sNode218 sNode218 sNode263
def sNode265 : StructuralTree := .branch .d sNode31 sNode41 sNode41 sNode256
def sNode266 : StructuralTree := .branch .q sNode46 sNode199 sNode101 sNode44
def sNode267 : StructuralTree := .branch .p sNode266 sNode198 sNode43 sNode42
def sNode268 : StructuralTree := .branch .d sNode31 sNode188 sNode41 sNode267
def sNode269 : StructuralTree := .branch .c sNode265 sNode254 sNode32 sNode268
def sNode270 : StructuralTree := .branch .b sNode269 sNode186 sNode186 sNode260
def sNode271 : StructuralTree := .branch .q sNode46 sNode199 sNode199 sNode199
def sNode272 : StructuralTree := .branch .p sNode271 sNode198 sNode198 sNode198
def sNode273 : StructuralTree := .branch .d sNode272 sNode188 sNode188 sNode188
def sNode274 : StructuralTree := .branch .c sNode273 sNode187 sNode187 sNode187
def sNode275 : StructuralTree := .branch .b sNode274 sNode240 sNode239 sNode218
def sNode276 : StructuralTree := .branch .a sNode270 sNode218 sNode218 sNode275
def sNode277 : StructuralTree := .branch .e sNode262 sNode264 sNode264 sNode276
def sNode278 : StructuralTree := .branch .q sNode46 sNode44 sNode46 sNode101
def sNode279 : StructuralTree := .branch .q sNode81 sNode44 sNode81 sNode81
def sNode280 : StructuralTree := .branch .p sNode278 sNode42 sNode278 sNode279
def sNode281 : StructuralTree := .branch .d sNode15 sNode21 sNode280 sNode21
def sNode282 : StructuralTree := .branch .c sNode15 sNode20 sNode281 sNode20
def sNode283 : StructuralTree := .branch .q sNode46 sNode199 sNode46 sNode101
def sNode284 : StructuralTree := .branch .p sNode283 sNode198 sNode283 sNode200
def sNode285 : StructuralTree := .branch .d sNode15 sNode188 sNode284 sNode21
def sNode286 : StructuralTree := .branch .c sNode15 sNode20 sNode285 sNode20
def sNode287 : StructuralTree := .branch .q sNode87 sNode199 sNode87 sNode199
def sNode288 : StructuralTree := .branch .p sNode287 sNode198 sNode287 sNode198
def sNode289 : StructuralTree := .branch .d sNode15 sNode188 sNode288 sNode188
def sNode290 : StructuralTree := .branch .c sNode15 sNode18 sNode289 sNode187
def sNode291 : StructuralTree := .branch .b sNode282 sNode18 sNode286 sNode290
def sNode292 : StructuralTree := .branch .b sNode15 sNode218 sNode218 sNode218
def sNode293 : StructuralTree := .branch .d sNode18 sNode188 sNode284 sNode21
def sNode294 : StructuralTree := .branch .c sNode18 sNode20 sNode293 sNode20
def sNode295 : StructuralTree := .branch .d sNode20 sNode188 sNode188 sNode188
def sNode296 : StructuralTree := .branch .c sNode295 sNode187 sNode187 sNode187
def sNode297 : StructuralTree := .branch .b sNode294 sNode186 sNode296 sNode186
def sNode298 : StructuralTree := .branch .q sNode1 sNode199 sNode1 sNode199
def sNode299 : StructuralTree := .branch .p sNode298 sNode198 sNode298 sNode198
def sNode300 : StructuralTree := .branch .d sNode15 sNode188 sNode299 sNode188
def sNode301 : StructuralTree := .branch .c sNode15 sNode15 sNode300 sNode187
def sNode302 : StructuralTree := .branch .b sNode301 sNode218 sNode218 sNode218
def sNode303 : StructuralTree := .branch .a sNode291 sNode292 sNode297 sNode302
def sNode304 : StructuralTree := .branch .b sNode19 sNode186 sNode263 sNode186
def sNode305 : StructuralTree := .branch .a sNode304 sNode218 sNode263 sNode218
def sNode306 : StructuralTree := .branch .d sNode15 sNode21 sNode284 sNode21
def sNode307 : StructuralTree := .branch .q sNode80 sNode199 sNode80 sNode80
def sNode308 : StructuralTree := .branch .p sNode307 sNode198 sNode307 sNode42
def sNode309 : StructuralTree := .branch .d sNode284 sNode188 sNode284 sNode308
def sNode310 : StructuralTree := .branch .q sNode84 sNode199 sNode84 sNode84
def sNode311 : StructuralTree := .branch .p sNode310 sNode198 sNode310 sNode81
def sNode312 : StructuralTree := .branch .d sNode20 sNode188 sNode311 sNode80
def sNode313 : StructuralTree := .branch .c sNode306 sNode20 sNode309 sNode312
def sNode314 : StructuralTree := .branch .d sNode15 sNode188 sNode188 sNode188
def sNode315 : StructuralTree := .branch .c sNode314 sNode187 sNode187 sNode187
def sNode316 : StructuralTree := .branch .b sNode313 sNode186 sNode315 sNode186
def sNode317 : StructuralTree := .branch .d sNode18 sNode188 sNode188 sNode188
def sNode318 : StructuralTree := .branch .c sNode317 sNode187 sNode187 sNode187
def sNode319 : StructuralTree := .branch .b sNode318 sNode240 sNode218 sNode239
def sNode320 : StructuralTree := .branch .a sNode316 sNode218 sNode319 sNode218
def sNode321 : StructuralTree := .branch .q sNode85 sNode199 sNode85 sNode199
def sNode322 : StructuralTree := .branch .p sNode321 sNode198 sNode321 sNode198
def sNode323 : StructuralTree := .branch .d sNode19 sNode188 sNode322 sNode188
def sNode324 : StructuralTree := .branch .c sNode19 sNode20 sNode323 sNode187
def sNode325 : StructuralTree := .branch .b sNode324 sNode186 sNode263 sNode186
def sNode326 : StructuralTree := .branch .a sNode325 sNode218 sNode263 sNode218
def sNode327 : StructuralTree := .branch .e sNode303 sNode305 sNode320 sNode326
def sNode328 : StructuralTree := .branch .y sNode238 sNode245 sNode277 sNode327
def sNode329 : StructuralTree := .branch .c sNode106 sNode17 sNode84 sNode85
def sNode330 : StructuralTree := .branch .b sNode106 sNode329 sNode87 sNode85
def sNode331 : StructuralTree := .branch .a sNode1 sNode17 sNode16 sNode330
def sNode332 : StructuralTree := .branch .c sNode106 sNode31 sNode87 sNode87
def sNode333 : StructuralTree := .branch .q sNode45 sNode46 sNode199 sNode46
def sNode334 : StructuralTree := .branch .p sNode43 sNode333 sNode198 sNode333
def sNode335 : StructuralTree := .branch .d sNode41 sNode31 sNode41 sNode334
def sNode336 : StructuralTree := .branch .p sNode81 sNode187 sNode187 sNode187
def sNode337 : StructuralTree := .branch .d sNode80 sNode31 sNode80 sNode336
def sNode338 : StructuralTree := .branch .q sNode101 sNode46 sNode199 sNode46
def sNode339 : StructuralTree := .branch .p sNode81 sNode338 sNode198 sNode338
def sNode340 : StructuralTree := .branch .d sNode80 sNode31 sNode41 sNode339
def sNode341 : StructuralTree := .branch .c sNode32 sNode335 sNode337 sNode340
def sNode342 : StructuralTree := .branch .p sNode81 sNode186 sNode186 sNode186
def sNode343 : StructuralTree := .branch .d sNode80 sNode31 sNode188 sNode342
def sNode344 : StructuralTree := .branch .c sNode87 sNode343 sNode187 sNode87
def sNode345 : StructuralTree := .branch .d sNode80 sNode32 sNode41 sNode339
def sNode346 : StructuralTree := .branch .c sNode84 sNode345 sNode84 sNode1
def sNode347 : StructuralTree := .branch .b sNode332 sNode341 sNode344 sNode346
def sNode348 : StructuralTree := .branch .a sNode16 sNode92 sNode16 sNode347
def sNode349 : StructuralTree := .branch .p sNode81 sNode263 sNode263 sNode263
def sNode350 : StructuralTree := .branch .d sNode80 sNode17 sNode188 sNode349
def sNode351 : StructuralTree := .branch .c sNode84 sNode350 sNode187 sNode85
def sNode352 : StructuralTree := .branch .b sNode87 sNode351 sNode186 sNode85
def sNode353 : StructuralTree := .branch .a sNode16 sNode17 sNode1 sNode352
def sNode354 : StructuralTree := .branch .d sNode41 sNode31 sNode41 sNode339
def sNode355 : StructuralTree := .branch .c sNode84 sNode354 sNode84 sNode120
def sNode356 : StructuralTree := .branch .c sNode106 sNode122 sNode0 sNode87
def sNode357 : StructuralTree := .branch .b sNode87 sNode355 sNode87 sNode356
def sNode358 : StructuralTree := .branch .p sNode81 sNode218 sNode218 sNode218
def sNode359 : StructuralTree := .branch .d sNode80 sNode16 sNode188 sNode358
def sNode360 : StructuralTree := .branch .c sNode1 sNode359 sNode187 sNode1
def sNode361 : StructuralTree := .branch .b sNode1 sNode360 sNode218 sNode1
def sNode362 : StructuralTree := .branch .p sNode81 sNode188 sNode188 sNode188
def sNode363 : StructuralTree := .branch .d sNode80 sNode339 sNode362 sNode339
def sNode364 : StructuralTree := .branch .c sNode84 sNode363 sNode84 sNode1
def sNode365 : StructuralTree := .branch .b sNode87 sNode364 sNode87 sNode1
def sNode366 : StructuralTree := .branch .a sNode126 sNode357 sNode361 sNode365
def sNode367 : StructuralTree := .branch .e sNode331 sNode348 sNode353 sNode366
def sNode368 : StructuralTree := .branch .q sNode45 sNode45 sNode199 sNode46
def sNode369 : StructuralTree := .branch .p sNode43 sNode43 sNode198 sNode368
def sNode370 : StructuralTree := .branch .d sNode16 sNode246 sNode188 sNode369
def sNode371 : StructuralTree := .branch .c sNode32 sNode32 sNode32 sNode370
def sNode372 : StructuralTree := .branch .b sNode31 sNode31 sNode31 sNode371
def sNode373 : StructuralTree := .branch .q sNode46 sNode45 sNode199 sNode46
def sNode374 : StructuralTree := .branch .p sNode373 sNode43 sNode198 sNode373
def sNode375 : StructuralTree := .branch .d sNode31 sNode41 sNode41 sNode374
def sNode376 : StructuralTree := .branch .d sNode31 sNode41 sNode188 sNode374
def sNode377 : StructuralTree := .branch .c sNode375 sNode32 sNode254 sNode376
def sNode378 : StructuralTree := .branch .b sNode377 sNode186 sNode186 sNode260
def sNode379 : StructuralTree := .branch .a sNode372 sNode16 sNode16 sNode378
def sNode380 : StructuralTree := .branch .b sNode274 sNode239 sNode240 sNode218
def sNode381 : StructuralTree := .branch .a sNode378 sNode218 sNode218 sNode380
def sNode382 : StructuralTree := .branch .e sNode379 sNode264 sNode264 sNode381
def sNode383 : StructuralTree := .branch .b sNode0 sNode240 sNode240 sNode240
def sNode384 : StructuralTree := .branch .a sNode2 sNode2 sNode239 sNode383
def sNode385 : StructuralTree := .branch .a sNode383 sNode240 sNode240 sNode240
def sNode386 : StructuralTree := .branch .e sNode384 sNode243 sNode239 sNode385
def sNode387 : StructuralTree := .branch .q sNode46 sNode46 sNode199 sNode101
def sNode388 : StructuralTree := .branch .p sNode387 sNode387 sNode198 sNode81
def sNode389 : StructuralTree := .branch .d sNode388 sNode388 sNode188 sNode80
def sNode390 : StructuralTree := .branch .c sNode1 sNode389 sNode84 sNode84
def sNode391 : StructuralTree := .branch .b sNode1 sNode390 sNode87 sNode87
def sNode392 : StructuralTree := .branch .q sNode101 sNode46 sNode199 sNode101
def sNode393 : StructuralTree := .branch .p sNode81 sNode392 sNode198 sNode81
def sNode394 : StructuralTree := .branch .d sNode80 sNode393 sNode188 sNode80
def sNode395 : StructuralTree := .branch .c sNode87 sNode394 sNode0 sNode106
def sNode396 : StructuralTree := .branch .d sNode80 sNode188 sNode188 sNode188
def sNode397 : StructuralTree := .branch .c sNode396 sNode187 sNode187 sNode187
def sNode398 : StructuralTree := .branch .b sNode395 sNode397 sNode186 sNode186
def sNode399 : StructuralTree := .branch .b sNode1 sNode218 sNode218 sNode218
def sNode400 : StructuralTree := .branch .a sNode391 sNode398 sNode399 sNode399
def sNode401 : StructuralTree := .branch .b sNode390 sNode274 sNode186 sNode186
def sNode402 : StructuralTree := .branch .b sNode397 sNode218 sNode240 sNode239
def sNode403 : StructuralTree := .branch .a sNode401 sNode402 sNode218 sNode218
def sNode404 : StructuralTree := .branch .b sNode85 sNode263 sNode186 sNode186
def sNode405 : StructuralTree := .branch .a sNode404 sNode263 sNode218 sNode218
def sNode406 : StructuralTree := .branch .e sNode400 sNode403 sNode405 sNode405
def sNode407 : StructuralTree := .branch .y sNode367 sNode382 sNode386 sNode406
def sNode408 : StructuralTree := .branch .c sNode106 sNode19 sNode85 sNode84
def sNode409 : StructuralTree := .branch .b sNode106 sNode408 sNode85 sNode87
def sNode410 : StructuralTree := .branch .b sNode106 sNode15 sNode1 sNode1
def sNode411 : StructuralTree := .branch .a sNode1 sNode175 sNode409 sNode410
def sNode412 : StructuralTree := .branch .c sNode1 sNode15 sNode157 sNode15
def sNode413 : StructuralTree := .branch .b sNode1 sNode412 sNode138 sNode18
def sNode414 : StructuralTree := .branch .p sNode81 sNode198 sNode232 sNode198
def sNode415 : StructuralTree := .branch .d sNode21 sNode15 sNode414 sNode21
def sNode416 : StructuralTree := .branch .c sNode20 sNode15 sNode415 sNode20
def sNode417 : StructuralTree := .branch .b sNode146 sNode416 sNode145 sNode18
def sNode418 : StructuralTree := .branch .c sNode106 sNode18 sNode87 sNode87
def sNode419 : StructuralTree := .branch .q sNode101 sNode46 sNode46 sNode199
def sNode420 : StructuralTree := .branch .p sNode81 sNode419 sNode419 sNode198
def sNode421 : StructuralTree := .branch .d sNode80 sNode18 sNode420 sNode21
def sNode422 : StructuralTree := .branch .c sNode20 sNode18 sNode421 sNode20
def sNode423 : StructuralTree := .branch .q sNode101 sNode44 sNode46 sNode199
def sNode424 : StructuralTree := .branch .p sNode81 sNode42 sNode423 sNode198
def sNode425 : StructuralTree := .branch .d sNode80 sNode20 sNode424 sNode4
def sNode426 : StructuralTree := .branch .c sNode84 sNode425 sNode1 sNode84
def sNode427 : StructuralTree := .branch .c sNode87 sNode18 sNode87 sNode187
def sNode428 : StructuralTree := .branch .b sNode418 sNode422 sNode426 sNode427
def sNode429 : StructuralTree := .branch .c sNode1 sNode15 sNode1 sNode187
def sNode430 : StructuralTree := .branch .b sNode15 sNode15 sNode429 sNode218
def sNode431 : StructuralTree := .branch .a sNode413 sNode417 sNode428 sNode430
def sNode432 : StructuralTree := .branch .d sNode21 sNode15 sNode420 sNode21
def sNode433 : StructuralTree := .branch .q sNode101 sNode46 sNode101 sNode199
def sNode434 : StructuralTree := .branch .p sNode81 sNode433 sNode81 sNode198
def sNode435 : StructuralTree := .branch .d sNode80 sNode434 sNode80 sNode80
def sNode436 : StructuralTree := .branch .c sNode84 sNode432 sNode435 sNode84
def sNode437 : StructuralTree := .branch .c sNode106 sNode144 sNode87 sNode0
def sNode438 : StructuralTree := .branch .b sNode87 sNode436 sNode437 sNode87
def sNode439 : StructuralTree := .branch .q sNode101 sNode46 sNode45 sNode199
def sNode440 : StructuralTree := .branch .q sNode101 sNode43 sNode43 sNode199
def sNode441 : StructuralTree := .branch .p sNode81 sNode439 sNode440 sNode198
def sNode442 : StructuralTree := .branch .d sNode80 sNode18 sNode441 sNode21
def sNode443 : StructuralTree := .branch .c sNode84 sNode442 sNode1 sNode84
def sNode444 : StructuralTree := .branch .b sNode87 sNode443 sNode1 sNode87
def sNode445 : StructuralTree := .branch .b sNode1 sNode429 sNode1 sNode218
def sNode446 : StructuralTree := .branch .a sNode171 sNode438 sNode444 sNode445
def sNode447 : StructuralTree := .branch .b sNode1 sNode19 sNode1 sNode0
def sNode448 : StructuralTree := .branch .b sNode87 sNode19 sNode85 sNode186
def sNode449 : StructuralTree := .branch .c sNode84 sNode19 sNode85 sNode187
def sNode450 : StructuralTree := .branch .b sNode87 sNode449 sNode85 sNode186
def sNode451 : StructuralTree := .branch .a sNode447 sNode448 sNode450 sNode1
def sNode452 : StructuralTree := .branch .e sNode411 sNode431 sNode446 sNode451
def sNode453 : StructuralTree := .branch .q sNode46 sNode45 sNode46 sNode44
def sNode454 : StructuralTree := .branch .q sNode43 sNode43 sNode43 sNode44
def sNode455 : StructuralTree := .branch .p sNode453 sNode454 sNode453 sNode42
def sNode456 : StructuralTree := .branch .d sNode15 sNode21 sNode455 sNode21
def sNode457 : StructuralTree := .branch .c sNode15 sNode20 sNode456 sNode20
def sNode458 : StructuralTree := .branch .q sNode31 sNode199 sNode31 sNode199
def sNode459 : StructuralTree := .branch .p sNode458 sNode198 sNode458 sNode198
def sNode460 : StructuralTree := .branch .d sNode15 sNode188 sNode459 sNode188
def sNode461 : StructuralTree := .branch .c sNode15 sNode187 sNode460 sNode18
def sNode462 : StructuralTree := .branch .q sNode46 sNode45 sNode46 sNode199
def sNode463 : StructuralTree := .branch .q sNode43 sNode43 sNode43 sNode199
def sNode464 : StructuralTree := .branch .p sNode462 sNode463 sNode462 sNode198
def sNode465 : StructuralTree := .branch .d sNode15 sNode21 sNode464 sNode188
def sNode466 : StructuralTree := .branch .c sNode15 sNode20 sNode465 sNode20
def sNode467 : StructuralTree := .branch .b sNode457 sNode461 sNode466 sNode18
def sNode468 : StructuralTree := .branch .q sNode16 sNode199 sNode16 sNode199
def sNode469 : StructuralTree := .branch .p sNode468 sNode198 sNode468 sNode198
def sNode470 : StructuralTree := .branch .d sNode15 sNode188 sNode469 sNode188
def sNode471 : StructuralTree := .branch .c sNode15 sNode187 sNode470 sNode15
def sNode472 : StructuralTree := .branch .b sNode471 sNode218 sNode218 sNode218
def sNode473 : StructuralTree := .branch .d sNode18 sNode21 sNode464 sNode188
def sNode474 : StructuralTree := .branch .c sNode18 sNode20 sNode473 sNode20
def sNode475 : StructuralTree := .branch .b sNode474 sNode186 sNode296 sNode186
def sNode476 : StructuralTree := .branch .a sNode467 sNode472 sNode475 sNode292
def sNode477 : StructuralTree := .branch .q sNode17 sNode199 sNode17 sNode199
def sNode478 : StructuralTree := .branch .p sNode477 sNode198 sNode477 sNode198
def sNode479 : StructuralTree := .branch .d sNode19 sNode188 sNode478 sNode188
def sNode480 : StructuralTree := .branch .c sNode19 sNode187 sNode479 sNode20
def sNode481 : StructuralTree := .branch .b sNode480 sNode186 sNode263 sNode186
def sNode482 : StructuralTree := .branch .a sNode481 sNode218 sNode263 sNode218
def sNode483 : StructuralTree := .branch .d sNode15 sNode21 sNode464 sNode21
def sNode484 : StructuralTree := .branch .q sNode32 sNode44 sNode32 sNode199
def sNode485 : StructuralTree := .branch .p sNode484 sNode42 sNode484 sNode198
def sNode486 : StructuralTree := .branch .d sNode20 sNode3 sNode485 sNode188
def sNode487 : StructuralTree := .branch .q sNode41 sNode44 sNode41 sNode199
def sNode488 : StructuralTree := .branch .p sNode487 sNode42 sNode487 sNode198
def sNode489 : StructuralTree := .branch .d sNode464 sNode488 sNode464 sNode188
def sNode490 : StructuralTree := .branch .c sNode483 sNode486 sNode489 sNode20
def sNode491 : StructuralTree := .branch .b sNode490 sNode186 sNode315 sNode186
def sNode492 : StructuralTree := .branch .b sNode318 sNode239 sNode218 sNode240
def sNode493 : StructuralTree := .branch .a sNode491 sNode218 sNode492 sNode218
def sNode494 : StructuralTree := .branch .e sNode476 sNode482 sNode493 sNode305
def sNode495 : StructuralTree := .branch .q sNode43 sNode43 sNode101 sNode199
def sNode496 : StructuralTree := .branch .q sNode45 sNode46 sNode101 sNode199
def sNode497 : StructuralTree := .branch .p sNode495 sNode496 sNode81 sNode198
def sNode498 : StructuralTree := .branch .q sNode46 sNode46 sNode101 sNode199
def sNode499 : StructuralTree := .branch .p sNode498 sNode498 sNode81 sNode198
def sNode500 : StructuralTree := .branch .d sNode497 sNode499 sNode80 sNode188
def sNode501 : StructuralTree := .branch .c sNode1 sNode500 sNode84 sNode84
def sNode502 : StructuralTree := .branch .b sNode1 sNode501 sNode87 sNode87
def sNode503 : StructuralTree := .branch .d sNode80 sNode434 sNode80 sNode188
def sNode504 : StructuralTree := .branch .c sNode87 sNode503 sNode106 sNode0
def sNode505 : StructuralTree := .branch .b sNode504 sNode397 sNode186 sNode186
def sNode506 : StructuralTree := .branch .a sNode502 sNode505 sNode399 sNode399
def sNode507 : StructuralTree := .branch .q sNode46 sNode44 sNode101 sNode199
def sNode508 : StructuralTree := .branch .p sNode507 sNode42 sNode81 sNode198
def sNode509 : StructuralTree := .branch .d sNode499 sNode508 sNode80 sNode188
def sNode510 : StructuralTree := .branch .c sNode1 sNode509 sNode84 sNode84
def sNode511 : StructuralTree := .branch .b sNode510 sNode274 sNode186 sNode186
def sNode512 : StructuralTree := .branch .b sNode397 sNode218 sNode239 sNode240
def sNode513 : StructuralTree := .branch .a sNode511 sNode512 sNode218 sNode218
def sNode514 : StructuralTree := .branch .e sNode506 sNode513 sNode405 sNode405
def sNode515 : StructuralTree := .branch .b sNode0 sNode3 sNode0 sNode239
def sNode516 : StructuralTree := .branch .a sNode515 sNode383 sNode383 sNode239
def sNode517 : StructuralTree := .branch .e sNode516 sNode244 sNode385 sNode239
def sNode518 : StructuralTree := .branch .y sNode452 sNode494 sNode514 sNode517
def sNode519 : StructuralTree := .branch .x sNode180 sNode328 sNode407 sNode518
def structuralTree : StructuralTree := sNode519

theorem structuralTree_valid : validStructuralTree emptyPartial structuralTree = true := by
  decide +kernel

theorem structural_theorem (K : ℕ) (hK : 6 ≤ K) (α : ℝ)
    (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (hEFX : IsAlphaEFX (inst K) α A) : Structural A := by
  exact validStructuralTree_sound K hK α hα emptyPartial structuralTree A
    (matches_empty A) structuralTree_valid hEFX

end ParetoEFX296.Approx.P034


open ParetoEFX296.Approx

theorem solution (K : ℕ) (hK : 6 ≤ K) (α : ℝ) (hα : (2 : ℝ) / 3 + 1 / (K : ℝ) < α)
    (A : Allocation Agent Good) (hEFX : IsAlphaEFX (inst K) α A) :
    bundle A (A .x) = {Good.x} ∧ bundle A (A .y) = {Good.y} := by
  have h := P034.structural_theorem K hK α hα A hEFX
  exact ⟨h.2.1, h.2.2.1⟩

#print axioms solution
