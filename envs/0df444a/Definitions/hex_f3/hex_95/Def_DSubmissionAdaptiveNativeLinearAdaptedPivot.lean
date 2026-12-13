-- Prove2me | Definitions.hex_f3.hex_95.Def_DSubmissionAdaptiveNativeLinearAdaptedPivot
-- name    : DSubmissionAdaptiveNativeLinearAdaptedPivot
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:50:02.981113+00:00
-- url     : https://prove2.me/theorems/f3956bb2-9aaa-5b28-9509-544deda46ca7
-- title:
--   D module Submission.AdaptiveNative.LinearAdaptedPivot
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_fa.hex_1f.Def_DSubmissionAdaptiveNativeAdaptiveProductChart
import Mathlib.LinearAlgebra.Matrix.Dual

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Explicit coordinates for an adapted endpoint

A canonical chart and an endpoint covector determine a pivot chart by two
binary operations. The first coefficient is the endpoint pairing. Clearing
the canonical pivot bit recovers every other coefficient. -/

namespace AdaptiveDFT.LinearAdaptedPivot

open AdaptiveLabelFrames

variable {ι E : Type*} [AddCommGroup E] [Module Bit E]

/-- Canonical coefficient vectors with the pivot removed. -/
abbrev Rest (p : ι) := LinearMap.ker (LinearMap.proj (R := Bit) (φ := fun _ : ι => Bit) p)

variable (B : (ι → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) (p : ι)

/-- Put the endpoint first, and project every other canonical column into
the orthogonal hyperplane. -/
def synth (x : Bit × Rest p) : E :=
  B x.2.val + (x.1 + c (B x.2.val)) • v

/-- Clear the pivot bit using the canonical coordinates of the endpoint.
This is XOR with the endpoint exactly when the input pivot is one. -/
def read (hp : (B.symm v) p = 1) (x : E) : Bit × Rest p :=
  (c x, ⟨B.symm x + (B.symm x p) • B.symm v, by
    change B.symm x p + B.symm x p * B.symm v p = 0
    simp [hp, CharTwo.add_self_eq_zero]⟩)

theorem cancel_smul {V : Type*} [AddCommGroup V] [Module Bit V] (z : V) (t : Bit) :
    t • z + t • z = 0 := by rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]

theorem read_synth (hp : (B.symm v) p = 1) (hv : c v = 1) (x : Bit × Rest p) :
    read B v c p hp (synth B v c p x) = x := by
  obtain ⟨t, z⟩ := x
  have hz : z.val p = 0 := z.property
  have hpc : (B.symm (synth B v c p (t,z))) p = t + c (B z.val) := by
    simp [synth, hp, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Prod.ext
  · change c (B z.val + (t + c (B z.val)) • v) = t
    simp [hv, smul_eq_mul, add_left_comm, CharTwo.add_self_eq_zero]
  · apply Subtype.ext
    change B.symm (synth B v c p (t,z)) + _ = z.val
    rw [hpc]
    simp [synth, add_assoc, cancel_smul]

theorem synth_read (hp : (B.symm v) p = 1) (hv : c v = 1) (x : E) :
    synth B v c p (read B v c p hp x) = x := by
  have hsum : c x + (c x + B.symm x p) = B.symm x p := by
    rw [←add_assoc, CharTwo.add_self_eq_zero, zero_add]
  simp [synth, read, hv, smul_eq_mul, hsum, add_assoc, cancel_smul]

/-- Linear equivalence from the explicit pivot-chart coefficients to the
physical vector, with the displayed coordinate reader as its inverse. -/
def chart (hp : (B.symm v) p = 1) (hv : c v = 1) : (Bit × Rest p) ≃ₗ[Bit] E where
  toFun := synth B v c p
  invFun := read B v c p hp
  left_inv := read_synth B v c p hp hv
  right_inv := synth_read B v c p hp hv
  map_add' x y := by simp [synth, add_smul]; abel
  map_smul' t x := by simp [synth, smul_add, smul_smul, smul_eq_mul, mul_add]

/-- The distinguished column is the norm-one endpoint. -/
theorem synth_first : synth B v c p (1,0) = v := by simp [synth]

variable [DecidableEq ι]

def restUnit (p j : ι) (hj : j ≠ p) : Rest p :=
  ⟨unit j, by change unit j p = 0; simp [unit, Ne.symm hj]⟩

/-- Every orthogonal prefix column is unchanged; the other nonpivot
columns acquire the specified endpoint pairing. -/
theorem synth_column {j : ι} (hj : j ≠ p) :
    synth B v c p (0,restUnit p j hj) = B (unit j) + c (B (unit j)) • v := by
  simp [synth,restUnit]

theorem synth_prefix {j : ι} (hj : j ≠ p) (hc : c (B (unit j)) = 0) :
    synth B v c p (0,restUnit p j hj) = B (unit j) := by
  rw [synth_column, hc, zero_smul, add_zero]

variable [Fintype ι]

theorem sum_units (x : ι → Bit) : ∑ i, x i • unit i = x := by
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unit, mul_ite]

theorem covector_eval (A : (ι → Bit) →ₗ[Bit] Bit) (x : ι → Bit) :
    A x = ∑ i, x i * A (unit i) := by
  calc
    A x = A (∑ i, x i • unit i) := by rw [sum_units]
    _ = _ := by simp [map_sum, smul_eq_mul]

/-- A norm-one endpoint perpendicular to every prefix column has an
available canonical pivot outside that prefix. -/
theorem exists_pivot (S : Finset ι) (hv : c v = 1)
    (hS : ∀ i ∈ S, c (B (unit i)) = 0) :
    ∃ p ∉ S, B.symm v p = 1 := by
  by_contra! hn
  have hsum := covector_eval (c.comp B.toLinearMap) (B.symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hv] at hsum
  have hz : ∀ j, B.symm v j * c (B (unit j)) = 0 := by
    intro j
    by_cases hj : j ∈ S
    · simp [hS j hj]
    · have h : B.symm v j = 0 ∨ B.symm v j = 1 := by
        generalize B.symm v j = t
        revert t
        decide
      rw [h.resolve_right (hn j hj), zero_mul]
  simp [hz] at hsum

section First

variable [LinearOrder ι]

def candidates (S : Finset ι) : Finset ι :=
  Finset.univ.filter fun j => j ∉ S ∧ B.symm v j = 1

omit [LinearOrder ι] in
theorem candidates_nonempty (S : Finset ι) (hv : c v = 1)
    (hS : ∀ i ∈ S, c (B (unit i)) = 0) : (candidates B v S).Nonempty := by
  obtain ⟨j, hjs, hjv⟩ := exists_pivot B v c S hv hS
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs, hjv⟩⟩

/-- First eligible nonzero canonical coordinate in the supplied ordering. -/
def firstPivot (S : Finset ι) (hv : c v = 1)
    (hS : ∀ i ∈ S, c (B (unit i)) = 0) : ι :=
  (candidates B v S).min' (candidates_nonempty B v c S hv hS)

theorem firstPivot_spec (S : Finset ι) (hv : c v = 1)
    (hS : ∀ i ∈ S, c (B (unit i)) = 0) :
    let p := firstPivot B v c S hv hS
    (p ∉ S ∧ B.symm v p = 1) ∧ ∀ j ∉ S, B.symm v j = 1 → p ≤ j := by
  have hm : firstPivot B v c S hv hS ∈ candidates B v S := Finset.min'_mem _ _
  exact ⟨(Finset.mem_filter.mp hm).2, fun j hj hvj =>
    Finset.min'_le (candidates B v S) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hvj⟩)⟩

end First

/-- Physical covector, represented in ordinary coordinate order. -/
def pairing {α : Type*} [Fintype α] (w : Vector α) : Vector α →ₗ[Bit] Bit where
  toFun := dot w
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    change (∑ i, w i * (t * x i)) = t * ∑ i, w i * x i
    simp_rw [mul_left_comm (w _) t, Finset.mul_sum]

/-- For a concrete norm-one label, the pivot chart applies directly
to the physical Gram pairing of the endpoint, in either canonical chart. -/
def labelChart [LinearOrder ι] {L a : ℕ} (ha : Even a)
    (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a)) (w : Fin L → Letter a) (S : Finset ι)
    (hS : ∀ i ∈ S, dot (gram (label w)) (C (unit i)) = 0) :
    let v := label w
    let c := pairing (gram v)
    let p := firstPivot C v c S (label_norm ha w) hS
    (Bit × Rest p) ≃ₗ[Bit] Vector (Tail L a) :=
  let v := label w
  let c := pairing (gram v)
  let p := firstPivot C v c S (label_norm ha w) hS
  chart C v c p (firstPivot_spec C v c S (label_norm ha w) hS).1.2 (label_norm ha w)

/-- For physical label space the dual column is the inverse Gram action
applied to the corresponding row of the canonical inverse matrix. -/
def dualColumn {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a)) (j : ι) :
    Vector (Tail L a) := ungram (fun t => C.symm (unit t) j)

omit [DecidableEq ι] [Fintype ι] in
theorem dualColumn_read {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a))
    (ha : Even a) (j : ι) (x : Vector (Tail L a)) :
    dot (gram (dualColumn C j)) x = C.symm x j := by
  rw [dualColumn,gram_ungram ha]
  change (∑ t, C.symm (unit t) j * x t) = _
  let A := (LinearMap.proj (R := Bit) (φ := fun _ : ι => Bit) j).comp C.symm.toLinearMap
  have hc := covector_eval A x
  change C.symm x j = ∑ t, x t * C.symm (unit t) j at hc
  simpa only [mul_comm] using hc.symm

omit [Fintype ι] in
theorem dualColumn_pair {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a))
    (ha : Even a) (i j : ι) :
    dot (gram (dualColumn C i)) (C (unit j)) = if i = j then 1 else 0 := by
  rw [dualColumn_read C ha, LinearEquiv.symm_apply_apply]
  rfl

/-- The physical Gram action with its explicit inverse on the common plane
and each even-size letter block. -/
def gramEquiv {L a : ℕ} (ha : Even a) : Vector (Tail L a) ≃ₗ[Bit] Vector (Tail L a) where
  toFun := gram
  invFun := ungram
  left_inv := ungram_gram ha
  right_inv := gram_ungram ha
  map_add' x y := by
    funext k
    rcases k with _ | (_ | ⟨i,u⟩) <;> simp [gram,blockImage,Finset.sum_add_distrib] <;> abel
  map_smul' s x := by
    funext k
    rcases k with _ | (_ | ⟨i,u⟩) <;>
      simp [gram,blockImage,smul_eq_mul,mul_add,Finset.mul_sum]

/-- Synthesize all dual columns at once by applying the inverse transpose
of the canonical chart followed by the inverse physical Gram action. -/
def dualChart {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a)) (ha : Even a) :
    (ι → Bit) ≃ₗ[Bit] Vector (Tail L a) :=
  (dotProductEquiv Bit ι).trans <| C.symm.dualMap.trans <|
    (dotProductEquiv Bit (Option (Tail L a))).symm.trans (gramEquiv ha).symm

theorem dualChart_pair {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a)) (ha : Even a)
    (u : ι → Bit) (x : Vector (Tail L a)) :
    dot (gram (dualChart C ha u)) x = ∑ j, u j * C.symm x j := by
  change dotProductEquiv Bit _ (gramEquiv ha (dualChart C ha u)) x = _
  simp only [dualChart, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply]
  rfl

theorem dualChart_coordinates {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a))
    (ha : Even a) (x : Vector (Tail L a)) (i : ι) :
    (dualChart C ha).symm x i = dot (gram x) (C (unit i)) := by
  have h := dualChart_pair C ha ((dualChart C ha).symm x) (C (unit i))
  simpa [unit,mul_ite] using h.symm

theorem dualChart_column {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a))
    (ha : Even a) (i : ι) : dualChart C ha (unit i) = dualColumn C i := by
  apply (gramEquiv ha).injective
  funext j
  have h := dualChart_pair C ha (unit i) (unit j)
  have hd := dualColumn_read C ha i (unit j)
  simp only [dot,unit,mul_ite,ite_mul,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h hd
  exact h.trans hd.symm

/-- The physical orthogonal complement of the entire canonical prefix
consists exactly of vectors whose dual coordinates vanish on that prefix. -/
theorem dualChart_complement {L a : ℕ} (C : (ι → Bit) ≃ₗ[Bit] Vector (Tail L a))
    (ha : Even a) (S : Finset ι) (y : Vector (Tail L a)) :
    (∀ x : Vector (Tail L a), (∀ j ∉ S, C.symm x j = 0) → dot (gram y) x = 0) ↔
      ∀ i ∈ S, (dualChart C ha).symm y i = 0 := by
  constructor
  · intro h i hi
    rw [dualChart_coordinates]
    apply h
    intro j hj
    have hji : j ≠ i := fun he => hj (he ▸ hi)
    simp [unit,hji]
  · intro hu x hx
    have h := dualChart_pair C ha ((dualChart C ha).symm y) x
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · rw [hu j hj, zero_mul]
    · rw [hx j hj, mul_zero]

/-- In the physical Cartesian chart the complement condition is exactly
vanishing of the dual entries indexed by the allowed base and star columns. -/
theorem product_target_orthogonal {L a : ℕ} (ha : Even a)
    (S : AdaptiveProductChart.ProductSets L a) (A o : AdaptiveProductChart.Anchors L a)
    (hA : ∀ i, A i ∈ S i) (ho : ∀ i, o i ∉ S i) (y : Vector (Tail L a)) :
    let hne : ∀ i, A i ≠ o i := fun i he => ho i (he ▸ hA i)
    let C := (AdaptiveProductChart.chart ha A o hne).symm
    (∀ x ∈ AdaptiveProductChart.targetSpan S, dot (gram y) x = 0) ↔
      ∀ j, (dualChart C ha).symm y (AdaptiveProductChart.frontTag S A o ho j) = 0 := by
  intro hne C
  have col (j : AdaptiveProductChart.Tag A o) :
      C (unit j) = AdaptiveProductChart.physicalColumn A o j := rfl
  constructor
  · intro h j
    rw [dualChart_coordinates, col]
    apply h
    rw [AdaptiveProductChart.target_span S A o hA ho]
    exact Submodule.subset_span ⟨j,rfl⟩
  · intro h x hx
    let f := pairing (gram y)
    have hker : AdaptiveProductChart.targetSpan S ≤ LinearMap.ker f := by
      rw [AdaptiveProductChart.target_span S A o hA ho]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have hj := h j
      rw [dualChart_coordinates, col] at hj
      exact hj
    exact hker hx

/-- Perpendicularity to every target label already supplies an admissible
pivot for a source endpoint in the actual canonical product chart. -/
theorem product_endpoint_pivot {L a : ℕ} (ha : Even a)
    (S : AdaptiveProductChart.ProductSets L a) (A o w : AdaptiveProductChart.Anchors L a)
    (hA : ∀ i, A i ∈ S i) (ho : ∀ i, o i ∉ S i)
    (hw : ∀ z, (∀ i, z i ∈ S i) → dot (gram (label w)) (label z) = 0) :
    let hne : ∀ i, A i ≠ o i := fun i he => ho i (he ▸ hA i)
    let C := (AdaptiveProductChart.chart ha A o hne).symm
    let F := Finset.univ.image (AdaptiveProductChart.frontTag S A o ho)
    ∃ p ∉ F, C.symm (label w) p = 1 := by
  intro hne C F
  let f := pairing (gram (label w))
  have hker : AdaptiveProductChart.targetSpan S ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact hw z hz
  apply exists_pivot C (label w) f F (label_norm ha w)
  intro j hj
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
  apply hker
  rw [AdaptiveProductChart.target_span S A o hA ho]
  exact Submodule.subset_span ⟨t,rfl⟩


end AdaptiveDFT.LinearAdaptedPivot


