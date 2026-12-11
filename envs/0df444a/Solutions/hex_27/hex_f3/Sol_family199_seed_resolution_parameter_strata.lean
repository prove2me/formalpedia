-- Prove2me | solution 1 for family199_seed_resolution_parameter_strata
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T11:24:11.502691+00:00
-- url     : https://prove2.me/submissions/f580a1ef-99d2-4ec6-94ea-e8995f8f4bb4

/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/
import Mathlib

namespace Family199

variable {K : Type*} [Field K]

/-- Coordinates in Ce with the ordered basis e, x, y, z, t, j. -/
abbrev CeCoords (K : Type*) := Fin 6 → K

/-- Coordinates in Cf with the ordered basis f, u, v, n. -/
abbrev CfCoords (K : Type*) := Fin 4 → K

/-- The augmentation takes the f coefficient. -/
def augmentation (a : CfCoords K) : K := a 0

/-- Right multiplication by u, in the displayed bases. -/
def rightU (q : K) (a : CeCoords K) : CfCoords K :=
  ![0, a 0, a 1 + a 2, (1 + q) * a 4]

/-- Right multiplication by the source element x + q^i y. -/
def rightEll (q : K) (i : ℕ) (a : CeCoords K) : CeCoords K :=
  ![0, a 0, q ^ i * a 0, q ^ (i + 1) * a 1 + a 2, 0, (1 + q ^ (i + 2)) * a 4]

theorem divided_preimage (c y : K) (hy : c = 0 → y = 0) : c * (y / c) = y := by
  by_cases hc : c = 0
  · simp [hc, hy hc]
  · rw [mul_comm, div_mul_cancel₀ _ hc]

theorem range_rightU (q : K) (v : CfCoords K) :
    v ∈ Set.range (rightU q) ↔ v 0 = 0 ∧ (1 + q = 0 → v 3 = 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [rightU]
    intro h
    simp [h]
  · rintro ⟨h0, hn⟩
    refine ⟨![v 1, v 2, 0, 0, v 3 / (1 + q), 0], ?_⟩
    funext i
    fin_cases i <;> simp [rightU, h0, divided_preimage _ _ hn]

theorem range_rightEll (q : K) (i : ℕ) (v : CeCoords K) :
    v ∈ Set.range (rightEll q i) ↔
      v 0 = 0 ∧ v 2 = q ^ i * v 1 ∧ v 4 = 0 ∧ (1 + q ^ (i + 2) = 0 → v 5 = 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [rightEll]
    intro h
    simp [h]
  · rintro ⟨h0, hy, ht, hj⟩
    refine ⟨![v 1, 0, v 3, 0, v 5 / (1 + q ^ (i + 2)), 0], ?_⟩
    funext l
    fin_cases l <;> simp [rightEll, h0, hy, ht, divided_preimage _ _ hj]

variable [CharP K 2]

theorem one_add_zero_iff (x : K) : 1 + x = 0 ↔ x = 1 := by
  rw [CharTwo.add_eq_zero, eq_comm]

theorem rightU_zero (q : K) (v : CeCoords K) :
    rightU q v = 0 ↔ v 0 = 0 ∧ v 2 = v 1 ∧ (1 + q) * v 4 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [rightU] using congrFun h 1,
      (CharTwo.add_eq_zero.mp (by simpa [rightU] using congrFun h 2)).symm,
      by simpa [rightU] using congrFun h 3⟩
  · rintro ⟨h0, hy, ht⟩
    funext j
    fin_cases j <;> simp [rightU, h0, hy, ht, CharTwo.add_self_eq_zero]

theorem rightEll_zero (q : K) (i : ℕ) (v : CeCoords K) :
    rightEll q i v = 0 ↔
      v 0 = 0 ∧ v 2 = q ^ (i + 1) * v 1 ∧ (1 + q ^ (i + 2)) * v 4 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [rightEll] using congrFun h 1,
      (CharTwo.add_eq_zero.mp (by simpa [rightEll] using congrFun h 3)).symm,
      by simpa [rightEll] using congrFun h 5⟩
  · rintro ⟨h0, hy, ht⟩
    funext j
    fin_cases j <;> simp [rightEll, h0, hy, ht, CharTwo.add_self_eq_zero]

omit [CharP K 2] in
theorem augmentation_surjective : Function.Surjective (augmentation (K := K)) :=
  fun a => ⟨![a, 0, 0, 0], rfl⟩

theorem rightU_comp (q : K) (v : CeCoords K) : rightU q (rightEll q 0 v) = 0 := by
  rw [rightU_zero]
  simp [rightEll]

theorem rightEll_succ_comp (q : K) (i : ℕ) (v : CeCoords K) :
    rightEll q i (rightEll q (i + 1) v) = 0 := by
  rw [rightEll_zero]
  simp [rightEll]

theorem exact_augmentation (q : K) :
    Function.Exact (rightU q) augmentation ↔ q ≠ 1 := by
  constructor
  · intro h hq
    let n : CfCoords K := ![0, 0, 0, 1]
    have hn : n ∈ Set.range (rightU q) := (h n).mp rfl
    have impossible := ((range_rightU q n).mp hn).2 ((one_add_zero_iff _).mpr hq)
    simp [n] at impossible
  · intro h v
    rw [range_rightU]
    simp [augmentation, one_add_zero_iff, h]

omit [CharP K 2] in
private theorem exact_pair {W : Type*} [Zero W] (q : K) (i : ℕ) (a b : K) (g : CeCoords K → W)
    (kernel : ∀ v, g v = 0 ↔ v 0 = 0 ∧ v 2 = q ^ i * v 1 ∧ a * v 4 = 0)
    (hb : b = 1 + q ^ (i + 2)) :
    Function.Exact (rightEll q i) g ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    constructor
    · intro ha
      let t : CeCoords K := ![0, 0, 0, 0, 1, 0]
      have ht : g t = 0 := (kernel t).mpr (by simp [t, ha])
      have impossible := ((range_rightEll q i t).mp ((h t).mp ht)).2.2.1
      simp [t] at impossible
    · intro hzero
      let j : CeCoords K := ![0, 0, 0, 0, 0, 1]
      have hj : g j = 0 := (kernel j).mpr (by simp [j])
      have impossible := ((range_rightEll q i j).mp ((h j).mp hj)).2.2.2 (hb ▸ hzero)
      simp [j] at impossible
  · rintro ⟨ha, hn⟩ v
    rw [kernel, range_rightEll, ← hb]
    simp [mul_eq_zero, ha, hn]

theorem exact_degree_one (q : K) :
    Function.Exact (rightEll q 0) (rightU q) ↔ q ≠ 1 ∧ q ^ 2 ≠ 1 := by
  simpa only [one_add_zero_iff, ne_eq] using
    exact_pair q 0 (1 + q) (1 + q ^ 2) (rightU q)
      (fun v => by simpa using rightU_zero q v) rfl

theorem exact_higher (q : K) (i : ℕ) :
    Function.Exact (rightEll q (i + 1)) (rightEll q i) ↔
      q ^ (i + 2) ≠ 1 ∧ q ^ (i + 3) ≠ 1 := by
  simpa only [one_add_zero_iff, ne_eq] using
    exact_pair q (i + 1) (1 + q ^ (i + 2)) (1 + q ^ (i + 3)) (rightEll q i)
      (rightEll_zero q i) rfl

/-- Exactness at degree 0 uses the augmentation, and degree i+2 uses rightEll i. -/
def exactAt (q : K) : ℕ → Prop
  | 0 => Function.Exact (rightU q) augmentation
  | 1 => Function.Exact (rightEll q 0) (rightU q)
  | i + 2 => Function.Exact (rightEll q (i + 1)) (rightEll q i)

theorem exactAt_positive (q : K) (n : ℕ) (hn : 0 < n) :
    exactAt q n ↔ q ^ n ≠ 1 ∧ q ^ (n + 1) ≠ 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simpa [exactAt] using exact_degree_one q
    | succ i => exact exact_higher q i

/-- The seed cascade is exact at every degree exactly when no positive power is 1. -/
theorem exact_all_iff (q : K) : (∀ n, exactAt q n) ↔ orderOf q = 0 := by
  rw [orderOf_eq_zero_iff']
  constructor
  · intro h n hn
    exact ((exactAt_positive q n hn).mp (h n)).1
  · intro h n
    by_cases hn : n = 0
    · subst n
      exact (exact_augmentation q).mpr (by simpa using h 1 Nat.one_pos)
    · have hp : 0 < n := Nat.pos_of_ne_zero hn
      exact (exactAt_positive q n hp).mpr ⟨h n hp, h (n + 1) (by omega)⟩

/-- At any finite order greater than one, the first defect is in degree order minus one. -/
theorem first_failure (q : K) (hn : 1 < orderOf q) :
    ¬ exactAt q (orderOf q - 1) ∧ ∀ n < orderOf q - 1, exactAt q n := by
  constructor
  · have hp : 0 < orderOf q - 1 := by omega
    intro h
    have hne := ((exactAt_positive q _ hp).mp h).2
    rw [show orderOf q - 1 + 1 = orderOf q by omega] at hne
    exact hne (pow_orderOf_eq_one q)
  · intro n hlt
    by_cases hz : n = 0
    · subst n
      apply (exact_augmentation q).mpr
      intro he
      have := orderOf_eq_one_iff.mpr he
      omega
    · apply (exactAt_positive q n (Nat.pos_of_ne_zero hz)).mpr
      constructor
      · intro he
        have := orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero hz) he
        omega
      · intro he
        have := orderOf_le_of_pow_eq_one (Nat.succ_pos n) he
        omega

theorem zero_exact (n : ℕ) : exactAt (0 : K) n := by
  have h : orderOf (0 : K) = 0 := by
    rw [orderOf_eq_zero_iff']
    intro m hm
    simp [zero_pow (Nat.ne_of_gt hm)]
  exact (exact_all_iff (0 : K)).mpr h n

/-- The vector in the last two basis coordinates. -/
def tailVector (p : K × K) : CeCoords K := ![0, 0, 0, 0, p.1, p.2]

/-- A cycle's t coordinate and its j coordinate when j is not a boundary. -/
noncomputable def tailResidual (b : K) (v : CeCoords K) : K × K := by
  classical
  exact (v 4, if b = 0 then v 5 else 0)

omit [CharP K 2] in
/-- Two tail coordinates give a unique representative modulo the coordinate image. -/
theorem tail_residual_unique (r b : K) (v : CeCoords K)
    (h0 : v 0 = 0) (hy : v 2 = r * v 1) :
    ∃! p : K × K, (b ≠ 0 → p.2 = 0) ∧
      (v - tailVector p) 0 = 0 ∧
      (v - tailVector p) 2 = r * (v - tailVector p) 1 ∧
      (v - tailVector p) 4 = 0 ∧ (b = 0 → (v - tailVector p) 5 = 0) := by
  classical
  refine ⟨tailResidual b v, ⟨?_, ?_⟩, ?_⟩
  · intro hb
    simp [tailResidual, hb]
  · exact ⟨by simp [tailVector, h0], by simp [tailVector, hy],
      by simp [tailVector, tailResidual], fun hz => by simp [tailVector, tailResidual, hz]⟩
  · rintro p ⟨hp, _, _, ht, hj⟩
    apply Prod.ext
    · change v 4 - p.1 = 0 at ht
      exact (sub_eq_zero.mp ht).symm
    · by_cases hb : b = 0
      · have h := hj hb
        change v 5 - p.2 = 0 at h
        simpa [tailResidual, hb] using (sub_eq_zero.mp h).symm
      · simpa [tailResidual, hb] using hp hb

/-- At degree i+2, the two residual coordinates represent t and j in a cycle. -/
theorem higher_residual (q : K) (i : ℕ) (v : CeCoords K) (hv : rightEll q i v = 0) :
    let b := 1 + q ^ (i + 3)
    ((q ^ (i + 2) ≠ 1 → (tailResidual b v).1 = 0) ∧
      rightEll q i (tailVector (tailResidual b v)) = 0) ∧
    ∃! p : K × K, (q ^ (i + 3) ≠ 1 → p.2 = 0) ∧
      v - tailVector p ∈ Set.range (rightEll q (i + 1)) := by
  obtain ⟨h0, hy, ht⟩ := (rightEll_zero q i v).mp hv
  constructor
  · constructor
    · intro h
      exact (mul_eq_zero.mp ht).resolve_left (fun hz => h ((one_add_zero_iff _).mp hz))
    · apply (rightEll_zero q i _).mpr
      exact ⟨by simp [tailVector], by simp [tailVector], by simpa [tailVector, tailResidual] using ht⟩
  · simpa only [ne_eq, range_rightEll, one_add_zero_iff] using
      tail_residual_unique (q ^ (i + 1)) (1 + q ^ (i + 3)) v h0 hy

end Family199
/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/

namespace Family199

variable {K : Type*} [Field K]

/-- Coordinates in fC with basis f, t, j, n. -/
abbrev LeftFCoords (K : Type*) := Fin 4 → K

/-- Coordinates in eC with basis e, x, y, z, u, v. -/
abbrev LeftECoords (K : Type*) := Fin 6 → K

/-- The first dual differential, given by left multiplication by u. -/
def leftU (q : K) (a : LeftFCoords K) : LeftECoords K :=
  ![0, q * a 1, a 1, a 2, a 0, a 3]

/-- Left multiplication by x + q^i y in the dual complex. -/
def leftEll (q : K) (i : ℕ) (a : LeftECoords K) : LeftECoords K :=
  ![0, a 0, q ^ i * a 0, q ^ i * a 1 + q * a 2, 0, (1 + q ^ i) * a 4]

theorem leftU_injective (q : K) : Function.Injective (leftU q) := by
  intro a b h
  funext i
  fin_cases i
  · simpa [leftU] using congrFun h 4
  · simpa [leftU] using congrFun h 2
  · simpa [leftU] using congrFun h 3
  · simpa [leftU] using congrFun h 5

theorem range_leftU (q : K) (v : LeftECoords K) :
    v ∈ Set.range (leftU q) ↔ v 0 = 0 ∧ v 1 = q * v 2 := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [leftU]
  · rintro ⟨h0, hx⟩
    refine ⟨![v 4, v 2, v 3, v 5], ?_⟩
    funext i
    fin_cases i <;> simp [leftU, h0, hx]

theorem leftEll_zero (q : K) (i : ℕ) (v : LeftECoords K) :
    leftEll q i v = 0 ↔
      v 0 = 0 ∧ q ^ i * v 1 + q * v 2 = 0 ∧ (1 + q ^ i) * v 4 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [leftEll] using congrFun h 1,
      by simpa [leftEll] using congrFun h 3,
      by simpa [leftEll] using congrFun h 5⟩
  · rintro ⟨h0, hz, hu⟩
    funext j
    fin_cases j <;> simp [leftEll, h0, hz, hu]

theorem range_leftEll (q : K) (i : ℕ) (v : LeftECoords K) :
    v ∈ Set.range (leftEll q i) ↔
      v 0 = 0 ∧ v 2 = q ^ i * v 1 ∧ v 4 = 0 ∧
      (q = 0 → q ^ i = 0 → v 3 = 0) ∧ (1 + q ^ i = 0 → v 5 = 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro hq hi
      change q ^ i * a 1 + q * a 2 = 0
      rw [hi, hq]
      simp
    · intro h
      have hh : (leftEll q i a) 5 = (1 + q ^ i) * a 4 := rfl
      rw [hh, h, zero_mul]
  · rintro ⟨h0, hy, hu, hz, hv⟩
    by_cases hq : q = 0
    · refine ⟨![v 1, v 3 / q ^ i, 0, 0, v 5 / (1 + q ^ i), 0], ?_⟩
      funext j
      fin_cases j <;>
        simp [leftEll, h0, hy, hu, divided_preimage _ _ (hz hq), divided_preimage _ _ hv]
    · refine ⟨![v 1, 0, v 3 / q, 0, v 5 / (1 + q ^ i), 0], ?_⟩
      funext j
      fin_cases j <;>
        simp [leftEll, h0, hy, hu, divided_preimage _ _ (fun h => (hq h).elim),
          divided_preimage _ _ hv]

variable [CharP K 2]

theorem dual_exact_one (q : K) : Function.Exact (leftU q) (leftEll q 0) := by
  intro v
  rw [leftEll_zero, range_leftU]
  simp [CharTwo.add_eq_zero, CharTwo.add_self_eq_zero]

/-- The coordinate coboundaries compose to zero at every parameter. -/
theorem leftEll_succ_comp (q : K) (i : ℕ) (v : LeftECoords K) :
    leftEll q (i + 1) (leftEll q i v) = 0 := by
  apply (leftEll_zero q (i + 1) _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · change q ^ (i + 1) * v 0 + q * (q ^ i * v 0) = 0
    rw [pow_succ', mul_assoc, CharTwo.add_self_eq_zero]
  · simp [leftEll]

/-- For nonzero q, the residual u and v coordinates measure all higher dual defects. -/
theorem higher_dual_residual (q : K) (hq : q ≠ 0) (i : ℕ) (v : LeftECoords K)
    (hv : leftEll q (i + 1) v = 0) :
    let b := 1 + q ^ i
    ((q ^ (i + 1) ≠ 1 → (tailResidual b v).1 = 0) ∧
      leftEll q (i + 1) (tailVector (tailResidual b v)) = 0) ∧
    ∃! p : K × K, (q ^ i ≠ 1 → p.2 = 0) ∧
      v - tailVector p ∈ Set.range (leftEll q i) := by
  obtain ⟨h0, hy, hU⟩ := (leftEll_zero q (i + 1) v).mp hv
  have hxy : v 2 = q ^ i * v 1 := by
    apply mul_left_cancel₀ hq
    rw [← mul_assoc, ← pow_succ']
    exact (CharTwo.add_eq_zero.mp hy).symm
  constructor
  · constructor
    · intro h
      exact (mul_eq_zero.mp hU).resolve_left (fun hz => h ((one_add_zero_iff _).mp hz))
    · apply (leftEll_zero q (i + 1) _).mpr
      exact ⟨by simp [tailVector], by simp [tailVector],
        by simpa [tailVector, tailResidual] using hU⟩
  · simpa only [range_leftEll, hq, false_implies, true_and, ne_eq, one_add_zero_iff] using
      tail_residual_unique (q ^ i) (1 + q ^ i) v h0 hxy

end Family199
/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/

namespace Family199

variable {K : Type*} [Field K] [CharP K 2]

/-- The coordinate dual differential as a linear map. -/
def leftEllLinear (q : K) (i : ℕ) : LeftECoords K →ₗ[K] LeftECoords K where
  toFun := leftEll q i
  map_add' v w := by
    funext j
    fin_cases j <;> simp [leftEll, Pi.add_apply, mul_add, add_assoc, add_comm, add_left_comm]
  map_smul' c v := by
    funext j
    fin_cases j <;> simp [leftEll, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm]

/-- Cycles in dual degree i+2 at the zero parameter. -/
abbrev zeroDualCycles (K : Type*) [Field K] (i : ℕ) :=
  LinearMap.ker (leftEllLinear (0 : K) (i + 1))

/-- The image of the preceding differential, with codomain restricted to cycles. -/
def zeroDualIncoming (i : ℕ) : LeftECoords K →ₗ[K] zeroDualCycles K i :=
  (leftEllLinear (0 : K) i).codRestrict _
    (fun v => LinearMap.mem_ker.mpr (leftEll_succ_comp 0 i v))

/-- Residual coordinates x minus y and v in degree two, y and z thereafter. -/
def zeroDualProjection (i : ℕ) : LeftECoords K →ₗ[K] K × K where
  toFun v := match i with
    | 0 => (v 1 - v 2, v 5)
    | _ + 1 => (v 2, v 3)
  map_add' v w := by
    (cases i <;> ext <;> simp [Pi.add_apply]); ring
  map_smul' c v := by
    cases i <;> ext <;> simp [Pi.smul_apply, smul_eq_mul, mul_sub]

/-- Restrict the residual projection to cycles. -/
def zeroDualResidual (i : ℕ) : zeroDualCycles K i →ₗ[K] K × K :=
  (zeroDualProjection i).comp (LinearMap.ker (leftEllLinear (0 : K) (i + 1))).subtype

omit [CharP K 2] in
private theorem zeroDualCycle_coordinates (i : ℕ) (v : zeroDualCycles K i) :
    (v : LeftECoords K) 0 = 0 ∧ (v : LeftECoords K) 4 = 0 := by
  have hv : leftEll (0 : K) (i + 1) (v : LeftECoords K) = 0 := LinearMap.mem_ker.mp v.property
  obtain ⟨h0, _, ht⟩ := (leftEll_zero _ _ _).mp hv
  exact ⟨h0, by simpa [pow_succ] using ht⟩

private theorem mem_zeroDualIncoming (i : ℕ) (v : zeroDualCycles K i) :
    v ∈ LinearMap.range (zeroDualIncoming i) ↔ (v : LeftECoords K) ∈ Set.range (leftEll 0 i) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

theorem zeroDualResidual_ker (i : ℕ) :
    LinearMap.ker (zeroDualResidual (K := K) i) = LinearMap.range (zeroDualIncoming i) := by
  ext v
  obtain ⟨h0, hu⟩ := zeroDualCycle_coordinates i v
  rw [LinearMap.mem_ker, mem_zeroDualIncoming, range_leftEll]
  cases i with
  | zero =>
    change (((v : LeftECoords K) 1 - (v : LeftECoords K) 2), (v : LeftECoords K) 5) = 0 ↔ _
    rw [Prod.mk_eq_zero, sub_eq_zero]
    simp [h0, hu, CharTwo.add_self_eq_zero, eq_comm]
  | succ i =>
    change ((v : LeftECoords K) 2, (v : LeftECoords K) 3) = 0 ↔ _
    simp [h0, hu, pow_succ]

omit [CharP K 2] in
theorem zeroDualResidual_surjective (i : ℕ) :
    Function.Surjective (zeroDualResidual (K := K) i) := by
  rintro ⟨x, y⟩
  cases i with
  | zero =>
    let v : LeftECoords K := ![0, x, 0, 0, 0, y]
    have hv : v ∈ LinearMap.ker (leftEllLinear (0 : K) (0 + 1)) := by
      apply LinearMap.mem_ker.mpr
      change leftEll (0 : K) (0 + 1) v = 0
      rw [leftEll_zero]
      simp [v]
    refine ⟨⟨v, hv⟩, ?_⟩
    change (v 1 - v 2, v 5) = (x, y)
    simp [v]
  | succ i =>
    let v : LeftECoords K := ![0, 0, x, y, 0, 0]
    have hv : v ∈ LinearMap.ker (leftEllLinear (0 : K) (i + 1 + 1)) := by
      apply LinearMap.mem_ker.mpr
      change leftEll (0 : K) (i + 1 + 1) v = 0
      rw [leftEll_zero]
      simp [v, pow_succ]
    exact ⟨⟨v, hv⟩, rfl⟩

/-- At q=0, each dual cohomology space from degree two is linearly equivalent to K². -/
noncomputable def zeroDualCohomology (i : ℕ) :
    (zeroDualCycles K i ⧸ LinearMap.range (zeroDualIncoming (K := K) i)) ≃ₗ[K] K × K := by
  rw [← zeroDualResidual_ker (K := K) i]
  exact (zeroDualResidual (K := K) i).quotKerEquivOfSurjective (zeroDualResidual_surjective i)

theorem zero_dual_dimension (i : ℕ) :
    Module.finrank K (zeroDualCycles K i ⧸ LinearMap.range (zeroDualIncoming (K := K) i)) = 2 := by
  rw [(zeroDualCohomology (K := K) i).finrank_eq, Module.finrank_prod, Module.finrank_self]

end Family199
/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/

namespace Family199

/-- Parameter strata in the source coordinates, with the zero-parameter dual dimensions. -/
theorem parameter_classification {K : Type*} [Field K] [CharP K 2] (q : K) :
    let u (a : Fin 6 → K) : Fin 4 → K := ![0, a 0, a 1 + a 2, (1 + q) * a 4]
    let aug (a : Fin 4 → K) : K := a 0
    let ell (i : ℕ) (a : Fin 6 → K) : Fin 6 → K :=
      ![0, a 0, q ^ i * a 0, q ^ (i + 1) * a 1 + a 2, 0, (1 + q ^ (i + 2)) * a 4]
    let exactDegree : ℕ → Prop := fun
      | 0 => Function.Exact u aug
      | 1 => Function.Exact (ell 0) u
      | i + 2 => Function.Exact (ell (i + 1)) (ell i)
    (exactDegree 0 ↔ q ≠ 1) ∧
    (∀ n : ℕ, 0 < n → (exactDegree n ↔ q ^ n ≠ 1 ∧ q ^ (n + 1) ≠ 1)) ∧
    ((∀ n, exactDegree n) ↔ orderOf q = 0) ∧
    (1 < orderOf q → ¬ exactDegree (orderOf q - 1) ∧ ∀ n < orderOf q - 1, exactDegree n) ∧
    ∀ i : ℕ, ∃ out : (Fin 6 → K) →ₗ[K] (Fin 6 → K),
      (∀ a, out a = ![0, a 0, 0, 0, 0, a 4]) ∧
      ∃ incoming : (Fin 6 → K) →ₗ[K] LinearMap.ker out,
        (∀ a, (incoming a : Fin 6 → K) =
          if i = 0 then ![0, a 0, a 0, a 1, 0, 0] else ![0, a 0, 0, 0, 0, a 4]) ∧
        Module.finrank K (LinearMap.ker out ⧸ LinearMap.range incoming) = 2 := by
  refine ⟨exact_augmentation q, exactAt_positive q, exact_all_iff q, first_failure q, ?_⟩
  intro i
  refine ⟨leftEllLinear 0 (i + 1), ?_, zeroDualIncoming i, ?_, zero_dual_dimension i⟩
  · intro a
    change leftEll (0 : K) (i + 1) a = _
    simp [leftEll, pow_succ]
  · intro a
    change leftEll (0 : K) i a = _
    cases i <;> simp [leftEll, pow_succ, CharTwo.add_self_eq_zero]

end Family199

theorem solution {K : Type*} [Field K] [CharP K 2] (q : K) :
    let u (a : Fin 6 → K) : Fin 4 → K := ![0, a 0, a 1 + a 2, (1 + q) * a 4]
    let aug (a : Fin 4 → K) : K := a 0
    let ell (i : ℕ) (a : Fin 6 → K) : Fin 6 → K :=
      ![0, a 0, q ^ i * a 0, q ^ (i + 1) * a 1 + a 2, 0, (1 + q ^ (i + 2)) * a 4]
    let exactDegree : ℕ → Prop := fun
      | 0 => Function.Exact u aug
      | 1 => Function.Exact (ell 0) u
      | i + 2 => Function.Exact (ell (i + 1)) (ell i)
    (exactDegree 0 ↔ q ≠ 1) ∧
    (∀ n : ℕ, 0 < n → (exactDegree n ↔ q ^ n ≠ 1 ∧ q ^ (n + 1) ≠ 1)) ∧
    ((∀ n, exactDegree n) ↔ orderOf q = 0) ∧
    (1 < orderOf q → ¬ exactDegree (orderOf q - 1) ∧ ∀ n < orderOf q - 1, exactDegree n) ∧
    ∀ i : ℕ, ∃ out : (Fin 6 → K) →ₗ[K] (Fin 6 → K),
      (∀ a, out a = ![0, a 0, 0, 0, 0, a 4]) ∧
      ∃ incoming : (Fin 6 → K) →ₗ[K] LinearMap.ker out,
        (∀ a, (incoming a : Fin 6 → K) =
          if i = 0 then ![0, a 0, a 0, a 1, 0, 0] else ![0, a 0, 0, 0, 0, a 4]) ∧
        Module.finrank K (LinearMap.ker out ⧸ LinearMap.range incoming) = 2 := Family199.parameter_classification q
