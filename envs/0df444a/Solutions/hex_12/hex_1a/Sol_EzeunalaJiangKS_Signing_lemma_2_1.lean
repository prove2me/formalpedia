-- Prove2me | solution 1 for EzeunalaJiangKS.Signing.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:25:02.850895+00:00
-- url     : https://prove2.me/submissions/42436466-1e95-4210-a8ce-6ffad0ed7027

import Definitions.hex_18.hex_80.Def_EzeunalaJiangKS_Signing_MatrixData

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

noncomputable section

open EzeunalaJiangKS.Signing

attribute [local instance] Classical.propDecidable

namespace P2M_121a82d4

open Matrix

variable {m : ℕ}

lemma quad_two (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) (a b : ℝ) :
    (a • (Pi.single i (1:ℝ) : Fin m → ℝ) + b • (Pi.single j (1:ℝ) : Fin m → ℝ)) ⬝ᵥ
      (M *ᵥ (a • (Pi.single i (1:ℝ) : Fin m → ℝ) + b • (Pi.single j (1:ℝ) : Fin m → ℝ))) =
      a * a * M i i + a * b * M i j + b * a * M j i + b * b * M j j := by
  simp [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct]
  ring

lemma psd_symm {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.PosSemidef) (i j : Fin m) :
    U j i = U i j := by
  have := hU.1.apply i j
  simpa using this

lemma psd_quad {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.PosSemidef) (x : Fin m → ℝ) :
    0 ≤ x ⬝ᵥ (U *ᵥ x) := by
  simpa using hU.dotProduct_mulVec_nonneg x

lemma psd_entry_bound {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.PosSemidef) (i j : Fin m) :
    U i j ≤ (U i i + U j j) / 2 ∧ -((U i i + U j j) / 2) ≤ U i j := by
  have h1 := psd_quad hU ((1:ℝ) • (Pi.single i (1:ℝ) : Fin m → ℝ) + (-1:ℝ) • (Pi.single j (1:ℝ) : Fin m → ℝ))
  have h2 := psd_quad hU ((1:ℝ) • (Pi.single i (1:ℝ) : Fin m → ℝ) + (1:ℝ) • (Pi.single j (1:ℝ) : Fin m → ℝ))
  rw [quad_two] at h1 h2
  rw [psd_symm hU i j] at h1 h2
  constructor <;> nlinarith

lemma psd_zero_row {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.PosSemidef) (i j : Fin m)
    (h : U i i = 0) : U i j = 0 := by
  by_contra hne
  set a : ℝ := -(U j j + 1) / (2 * U i j) with ha_def
  have ha : a * U i j = -(U j j + 1) / 2 := by
    rw [ha_def]; field_simp
  have h1 := psd_quad hU (a • (Pi.single i (1:ℝ) : Fin m → ℝ) + (1:ℝ) • (Pi.single j (1:ℝ) : Fin m → ℝ))
  rw [quad_two, psd_symm hU i j, h] at h1
  nlinarith

/-- the primal set -/
def Xs (L : Submodule ℝ (Fin m → ℝ)) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {U | U.PosSemidef ∧ (∀ v, U *ᵥ v ∈ L) ∧ ∀ i, U i i ≤ 1}

def Ys : Set (Matrix (Fin m) (Fin m) ℝ) := {Z | Z.PosSemidef}

lemma zero_mem_Xs (L : Submodule ℝ (Fin m → ℝ)) : (0 : Matrix (Fin m) (Fin m) ℝ) ∈ Xs L := by
  refine ⟨PosSemidef.zero, fun v => by simp, fun i => by simp⟩

lemma convex_Xs (L : Submodule ℝ (Fin m → ℝ)) : Convex ℝ (Xs L) := by
  intro U hU V hV a b ha hb hab
  refine ⟨(hU.1.smul ha).add (hV.1.smul hb), fun v => ?_, fun i => ?_⟩
  · rw [add_mulVec, smul_mulVec, smul_mulVec]
    exact L.add_mem (L.smul_mem _ (hU.2.1 v)) (L.smul_mem _ (hV.2.1 v))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := hU.2.2 i; have := hV.2.2 i
    nlinarith

lemma convex_Ys : Convex ℝ (Ys : Set (Matrix (Fin m) (Fin m) ℝ)) := by
  intro U hU V hV a b ha hb hab
  exact (PosSemidef.smul hU ha).add (PosSemidef.smul hV hb)

lemma isClosed_psd : IsClosed {U : Matrix (Fin m) (Fin m) ℝ | U.PosSemidef} := by
  have : {U : Matrix (Fin m) (Fin m) ℝ | U.PosSemidef} =
      {U | Uᴴ = U} ∩ ⋂ x : Fin m → ℝ, {U | 0 ≤ star x ⬝ᵥ (U *ᵥ x)} := by
    ext U
    rw [Set.mem_inter_iff, Set.mem_iInter]
    exact posSemidef_iff_dotProduct_mulVec
  rw [this]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) ?_
  refine isClosed_iInter fun x => isClosed_le continuous_const ?_
  fun_prop


lemma isClosed_Xs (L : Submodule ℝ (Fin m → ℝ)) : IsClosed (Xs L) := by
  have h2 : IsClosed {U : Matrix (Fin m) (Fin m) ℝ | ∀ v, U *ᵥ v ∈ L} := by
    have : {U : Matrix (Fin m) (Fin m) ℝ | ∀ v, U *ᵥ v ∈ L} =
        ⋂ v : Fin m → ℝ, (fun U : Matrix (Fin m) (Fin m) ℝ => U *ᵥ v) ⁻¹' (L : Set (Fin m → ℝ)) := by
      ext U; simp
    rw [this]
    exact isClosed_iInter fun v => IsClosed.preimage (by fun_prop) L.closed_of_finiteDimensional
  have h3 : IsClosed {U : Matrix (Fin m) (Fin m) ℝ | ∀ i, U i i ≤ 1} := by
    have : {U : Matrix (Fin m) (Fin m) ℝ | ∀ i, U i i ≤ 1} =
        ⋂ i : Fin m, {U : Matrix (Fin m) (Fin m) ℝ | U i i ≤ 1} := by
      ext U; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have : Xs L = {U : Matrix (Fin m) (Fin m) ℝ | U.PosSemidef} ∩
      ({U : Matrix (Fin m) (Fin m) ℝ | ∀ v, U *ᵥ v ∈ L} ∩ {U : Matrix (Fin m) (Fin m) ℝ | ∀ i, U i i ≤ 1}) := by
    rfl
  rw [this]
  exact isClosed_psd.inter (h2.inter h3)

lemma isCompact_Xs (L : Submodule ℝ (Fin m → ℝ)) : IsCompact (Xs L) := by
  have hB : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.pi Set.univ
      (fun _ : Fin m => Set.Icc (-1:ℝ) 1)) : Set (Matrix (Fin m) (Fin m) ℝ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  refine hB.of_isClosed_subset (isClosed_Xs L) ?_
  intro U hU
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i j
  have hb := psd_entry_bound hU.1 i j
  have hi := hU.2.2 i
  have hj := hU.2.2 j
  have hi0 : 0 ≤ U i i := hU.1.diag_nonneg
  have hj0 : 0 ≤ U j j := hU.1.diag_nonneg
  constructor <;> linarith [hb.1, hb.2]

/-- the Lagrangian -/
def lag (κ : ℝ) (U Z : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  -U.trace - κ * ∑ i, Z i i * U i i + ∑ i, ∑ j, Z i j * U i j

lemma lag_cont_U (κ : ℝ) (Z : Matrix (Fin m) (Fin m) ℝ) : Continuous (fun U => lag κ U Z) := by
  unfold lag Matrix.trace Matrix.diag
  fun_prop

lemma lag_cont_Z (κ : ℝ) (U : Matrix (Fin m) (Fin m) ℝ) : Continuous (fun Z => lag κ U Z) := by
  unfold lag
  fun_prop

lemma lag_affine_U (κ : ℝ) (Z : Matrix (Fin m) (Fin m) ℝ) (U V : Matrix (Fin m) (Fin m) ℝ)
    (a b : ℝ) (_hab : a + b = 1) :
    lag κ (a • U + b • V) Z = a * lag κ U Z + b * lag κ V Z := by
  have e1 : (a • U + b • V).trace = a * U.trace + b * V.trace := by
    simp [Matrix.trace_add, Matrix.trace_smul]
  have e2 : ∑ i, Z i i * (a • U + b • V) i i = a * ∑ i, Z i i * U i i + b * ∑ i, Z i i * V i i := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e3 : ∑ i, ∑ j, Z i j * (a • U + b • V) i j =
      a * ∑ i, ∑ j, Z i j * U i j + b * ∑ i, ∑ j, Z i j * V i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  unfold lag
  rw [e1, e2, e3]
  ring

lemma lag_affine_Z (κ : ℝ) (U : Matrix (Fin m) (Fin m) ℝ) (Z Z' : Matrix (Fin m) (Fin m) ℝ)
    (a b : ℝ) (hab : a + b = 1) :
    lag κ U (a • Z + b • Z') = a * lag κ U Z + b * lag κ U Z' := by
  have e2 : ∑ i, (a • Z + b • Z') i i * U i i = a * ∑ i, Z i i * U i i + b * ∑ i, Z' i i * U i i := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e3 : ∑ i, ∑ j, (a • Z + b • Z') i j * U i j =
      a * ∑ i, ∑ j, Z i j * U i j + b * ∑ i, ∑ j, Z' i j * U i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  unfold lag
  rw [e2, e3]
  have : U.trace = a * U.trace + b * U.trace := by rw [← add_mul, hab, one_mul]
  linear_combination (-1 : ℝ) * this

lemma qc_affine {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s)
    (φ : E → ℝ) (hφ : ∀ x y : E, ∀ a b : ℝ, a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y) :
    QuasiconvexOn ℝ s (fun x => (φ x : EReal)) ∧ QuasiconcaveOn ℝ s (fun x => (φ x : EReal)) := by
  have key1 : ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      φ (a • x + b • y) ≤ max (φ x) (φ y) := by
    intro x y a b ha hb hab
    rw [hφ x y a b hab]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    rcases le_total (φ x) (φ y) with h | h
    · rw [max_eq_right h]; nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
    · rw [max_eq_left h]; nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
  have key2 : ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      min (φ x) (φ y) ≤ φ (a • x + b • y) := by
    intro x y a b ha hb hab
    rw [hφ x y a b hab]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    rcases le_total (φ x) (φ y) with h | h
    · rw [min_eq_left h]; nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
    · rw [min_eq_right h]; nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
  constructor
  · intro r x hx y hy a b ha hb hab
    refine ⟨hs hx.1 hy.1 ha hb hab, ?_⟩
    have := key1 x y a b ha hb hab
    rcases le_total (φ x) (φ y) with h | h
    · rw [max_eq_right h] at this
      exact (EReal.coe_le_coe_iff.mpr this).trans hy.2
    · rw [max_eq_left h] at this
      exact (EReal.coe_le_coe_iff.mpr this).trans hx.2
  · intro r x hx y hy a b ha hb hab
    refine ⟨hs hx.1 hy.1 ha hb hab, ?_⟩
    have := key2 x y a b ha hb hab
    rcases le_total (φ x) (φ y) with h | h
    · rw [min_eq_left h] at this
      exact hx.2.trans (EReal.coe_le_coe_iff.mpr this)
    · rw [min_eq_right h] at this
      exact hy.2.trans (EReal.coe_le_coe_iff.mpr this)

lemma spec_real {C : Matrix (Fin m) (Fin m) ℝ} (hH : C.IsHermitian) :
    C = (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

lemma unit_real {C : Matrix (Fin m) (Fin m) ℝ} (hH : C.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

lemma trace_real {C : Matrix (Fin m) (Fin m) ℝ} (hH : C.IsHermitian) :
    C.trace = ∑ j, hH.eigenvalues j := by
  have := hH.trace_eq_sum_eigenvalues
  simpa using this


lemma exists_K (κ : ℝ) (hκ : 1 < κ) (Z : Matrix (Fin m) (Fin m) ℝ) (hZ : Z.PosSemidef) :
    ∃ K : Submodule ℝ (Fin m → ℝ), (m : ℝ) - m / κ ≤ Module.finrank ℝ K ∧
      ∀ x ∈ K, x ⬝ᵥ (Z *ᵥ x) ≤ κ * ∑ i, Z i i * x i ^ 2 := by
  set t : Fin m → ℝ := fun i => Real.sqrt (Z i i) with ht
  set s : Fin m → ℝ := fun i => (Real.sqrt (Z i i))⁻¹ with hs
  set C : Matrix (Fin m) (Fin m) ℝ := diagonal s * Z * diagonal s with hCdef
  have hCe : ∀ i j, C i j = s i * Z i j * s j := by
    intro i j; simp [C, diagonal_mul, mul_diagonal]
  have hC : C.PosSemidef := by
    have := hZ.mul_mul_conjTranspose_same (diagonal s)
    simpa [diagonal_conjTranspose] using this
  have hts : ∀ i, 0 < Z i i → t i * s i = 1 := by
    intro i hi
    simp only [t, s]
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hi)
  have hZC : ∀ i j, Z i j = t i * C i j * t j := by
    intro i j
    rw [hCe]
    by_cases hi : Z i i = 0
    · rw [psd_zero_row hZ i j hi]; ring
    by_cases hj : Z j j = 0
    · rw [psd_symm hZ j i, psd_zero_row hZ j i hj]; ring
    have hi' : 0 < Z i i := lt_of_le_of_ne hZ.diag_nonneg (Ne.symm hi)
    have hj' : 0 < Z j j := lt_of_le_of_ne hZ.diag_nonneg (Ne.symm hj)
    have h1 := hts i hi'
    have h2 := hts j hj'
    calc Z i j = (t i * s i) * Z i j * (t j * s j) := by rw [h1, h2]; ring
      _ = _ := by ring
  have hCdiag : ∀ i, C i i ≤ 1 := by
    intro i; rw [hCe]
    by_cases hi : Z i i = 0
    · simp [s, hi]
    · have hi' : 0 < Z i i := lt_of_le_of_ne hZ.diag_nonneg (Ne.symm hi)
      have h1 := hts i hi'
      have htt : t i * t i = Z i i := Real.mul_self_sqrt hZ.diag_nonneg
      have : s i * Z i i * s i = (t i * s i) * (t i * s i) := by rw [← htt]; ring
      rw [this, h1]; norm_num
  -- spectral data
  set hH := hC.1 with hHdef
  set ev := hH.eigenvalues with hev_def
  set V : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hVdef
  have hspec : C = V * diagonal ev * Vᵀ := spec_real hH
  have hVV : V * Vᵀ = 1 := unit_real hH
  have htr : C.trace = ∑ j, ev j := trace_real hH
  have hev : ∀ j, 0 ≤ ev j := fun j => hC.eigenvalues_nonneg j
  have htrC : C.trace ≤ m := by
    calc C.trace = ∑ i, C i i := rfl
      _ ≤ ∑ _i : Fin m, (1:ℝ) := Finset.sum_le_sum (fun i _ => hCdiag i)
      _ = m := by simp
  -- the bad index set
  have hJcard : ((Finset.univ.filter (fun j => κ < ev j)).card : ℝ) * κ ≤ m := by
    calc ((Finset.univ.filter (fun j => κ < ev j)).card : ℝ) * κ
        = ∑ _j ∈ Finset.univ.filter (fun j => κ < ev j), κ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => κ < ev j), ev j := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          exact le_of_lt (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j, ev j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => hev j)
      _ ≤ m := by rw [← htr]; exact htrC
  let Mt : Matrix (Fin m) (Fin m) ℝ := Vᵀ * diagonal t
  let ψ : (Fin m → ℝ) →ₗ[ℝ] ({j : Fin m // κ < ev j} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (fun j : {j : Fin m // κ < ev j} => (j : Fin m))).comp Mt.mulVecLin
  refine ⟨LinearMap.ker ψ, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    have h2 : Module.finrank ℝ (LinearMap.range ψ) ≤ Fintype.card {j : Fin m // κ < ev j} := by
      calc _ ≤ Module.finrank ℝ ({j : Fin m // κ < ev j} → ℝ) := Submodule.finrank_le _
        _ = Fintype.card {j : Fin m // κ < ev j} := Module.finrank_fintype_fun_eq_card ℝ
    rw [Module.finrank_fin_fun] at h1
    rw [Fintype.card_subtype] at h2
    have h3 : (Module.finrank ℝ (LinearMap.range ψ) : ℝ) + Module.finrank ℝ (LinearMap.ker ψ) = m := by
      exact_mod_cast h1
    have h4 : (Module.finrank ℝ (LinearMap.range ψ) : ℝ) ≤
        ((Finset.univ.filter (fun j => κ < ev j)).card : ℝ) := by exact_mod_cast h2
    have h5 : ((Finset.univ.filter (fun j => κ < ev j)).card : ℝ) ≤ m / κ := by
      rw [le_div_iff₀ (by linarith)]; exact hJcard
    linarith
  · intro x hx
    have hx0 : ∀ j : Fin m, κ < ev j → (Mt *ᵥ x) j = 0 := by
      intro j hj
      have := congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
      simpa [ψ, LinearMap.funLeft] using this
    set y : Fin m → ℝ := fun i => t i * x i with hy
    set w : Fin m → ℝ := Vᵀ *ᵥ y with hw
    have hwM : w = Mt *ᵥ x := by
      have e : Mt *ᵥ x = Vᵀ *ᵥ (diagonal t *ᵥ x) := by simp only [Mt, ← mulVec_mulVec]
      rw [e, hw]
      congr 1
      ext i
      simp [y, mulVec_diagonal]
    have hq : x ⬝ᵥ (Z *ᵥ x) = y ⬝ᵥ (C *ᵥ y) := by
      simp only [dotProduct, mulVec, y, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hZC i j]; ring
    have hq2 : y ⬝ᵥ (C *ᵥ y) = ∑ j, ev j * w j ^ 2 := by
      rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hw]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hn : ∑ j, w j ^ 2 = ∑ i, Z i i * x i ^ 2 := by
      have e1 : ∑ j, w j ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
      have e2 : w ⬝ᵥ w = y ⬝ᵥ y := by
        rw [hw, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
          hVV, one_mulVec]
      rw [e1, e2]
      simp only [dotProduct, y]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have htt : t i * t i = Z i i := Real.mul_self_sqrt hZ.diag_nonneg
      calc t i * x i * (t i * x i) = (t i * t i) * x i ^ 2 := by ring
        _ = _ := by rw [htt]
    have hle : ∑ j, ev j * w j ^ 2 ≤ ∑ j, κ * w j ^ 2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hj : κ < ev j
      · have : w j = 0 := by rw [hwM]; exact hx0 j hj
        simp [this]
      · push Not at hj
        exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    rw [hq, hq2]
    calc ∑ j, ev j * w j ^ 2 ≤ ∑ j, κ * w j ^ 2 := hle
      _ = κ * ∑ j, w j ^ 2 := by rw [Finset.mul_sum]
      _ = κ * ∑ i, Z i i * x i ^ 2 := by rw [hn]


lemma exists_orthonormal (W : Submodule ℝ (Fin m → ℝ)) :
    ∃ f : Fin (Module.finrank ℝ W) → (Fin m → ℝ), (∀ a, f a ∈ W) ∧
      ∀ a b, f a ⬝ᵥ f b = if a = b then 1 else 0 := by
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := W.map e.toLinearMap
  have hdim : Module.finrank ℝ W' = Module.finrank ℝ W := LinearEquiv.finrank_map_eq e W
  let b := (stdOrthonormalBasis ℝ W').reindex (finCongr hdim)
  refine ⟨fun a => e.symm (b a : EuclideanSpace ℝ (Fin m)), ?_, ?_⟩
  · intro a
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp (b a).2
    simp only
    rw [← hwe]
    simpa using hw
  · intro a c
    have h := orthonormal_iff_ite.mp b.orthonormal a c
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, dotProduct_comm]
    simp [e]

lemma bessel {k : ℕ} (f : Fin k → (Fin m → ℝ))
    (hf : ∀ a b, f a ⬝ᵥ f b = if a = b then 1 else 0) (i : Fin m) : ∑ a, f a i ^ 2 ≤ 1 := by
  set y : Fin m → ℝ := (Pi.single i 1 : Fin m → ℝ) - ∑ a, f a i • f a with hy
  have h0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
  have e1 : (Pi.single i 1 : Fin m → ℝ) ⬝ᵥ (Pi.single i 1 : Fin m → ℝ) = 1 := by simp
  have e2 : ∀ a, (Pi.single i 1 : Fin m → ℝ) ⬝ᵥ f a = f a i := by
    intro a; simp [single_dotProduct]
  have e2' : ∀ a, f a ⬝ᵥ (Pi.single i 1 : Fin m → ℝ) = f a i := by
    intro a; simp [dotProduct_single]
  have e3 : (∑ a, f a i • f a) ⬝ᵥ (∑ b, f b i • f b) = ∑ a, f a i ^ 2 := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hf, smul_eq_mul]
    simp [sq]
  have e4 : (Pi.single i 1 : Fin m → ℝ) ⬝ᵥ (∑ a, f a i • f a) = ∑ a, f a i ^ 2 := by
    simp only [dotProduct_sum, dotProduct_smul, e2, smul_eq_mul, sq]
  have e5 : (∑ a, f a i • f a) ⬝ᵥ (Pi.single i 1 : Fin m → ℝ) = ∑ a, f a i ^ 2 := by
    simp only [sum_dotProduct, smul_dotProduct, e2', smul_eq_mul, sq]
  have : y ⬝ᵥ y = 1 - ∑ a, f a i ^ 2 := by
    rw [hy, sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, e3, e4, e5]; ring
  linarith

def projM {k : ℕ} (f : Fin k → (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ a, f a i * f a j

lemma projM_psd {k : ℕ} (f : Fin k → (Fin m → ℝ)) : (projM f).PosSemidef := by
  have : projM f = (Matrix.of fun a i => f a i)ᴴ * Matrix.of (fun a i => f a i) := by
    ext i j; simp [projM, Matrix.mul_apply]
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma projM_mulVec {k : ℕ} (f : Fin k → (Fin m → ℝ)) (v : Fin m → ℝ) :
    projM f *ᵥ v = ∑ a, (f a ⬝ᵥ v) • f a := by
  ext i
  simp only [projM, mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma projM_trace {k : ℕ} (f : Fin k → (Fin m → ℝ))
    (hf : ∀ a b, f a ⬝ᵥ f b = if a = b then 1 else 0) : (projM f).trace = k := by
  simp only [Matrix.trace, Matrix.diag, projM, Matrix.of_apply]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ i, f a i * f a i = 1 := fun a => by
    have := hf a a; simpa [dotProduct] using this
  simp [this]

lemma projM_diag {k : ℕ} (f : Fin k → (Fin m → ℝ))
    (hf : ∀ a b, f a ⬝ᵥ f b = if a = b then 1 else 0) (i : Fin m) : projM f i i ≤ 1 := by
  simp only [projM, Matrix.of_apply]
  have := bessel f hf i
  simpa [sq] using this

lemma projM_quad {k : ℕ} (f : Fin k → (Fin m → ℝ)) (M : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ∑ j, M i j * projM f i j = ∑ a, f a ⬝ᵥ (M *ᵥ f a) := by
  simp only [projM, Matrix.of_apply, dotProduct, mulVec, Finset.mul_sum]
  calc ∑ i, ∑ j, ∑ a, M i j * (f a i * f a j) = ∑ i, ∑ a, ∑ j, M i j * (f a i * f a j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ a, ∑ i, ∑ j, M i j * (f a i * f a j) := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, f a i * (M i j * f a j) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun j _ => by ring)))

/-- dual lemma -/
lemma dual (L : Submodule ℝ (Fin m → ℝ)) (κ : ℝ) (hκ : 1 < κ) (Z : Matrix (Fin m) (Fin m) ℝ)
    (hZ : Z.PosSemidef) :
    ∃ U ∈ Xs L, lag κ U Z ≤ -((Module.finrank ℝ L : ℝ) - (m : ℝ) / κ) := by
  obtain ⟨K, hK1, hK2⟩ := exists_K κ hκ Z hZ
  have hW : (Module.finrank ℝ L : ℝ) - m / κ ≤ Module.finrank ℝ ↥(K ⊓ L) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K L
    have h2 : Module.finrank ℝ ↥(K ⊔ L) ≤ m := by
      have := Submodule.finrank_le (K ⊔ L)
      rwa [Module.finrank_fin_fun] at this
    have h3 : (Module.finrank ℝ ↥(K ⊔ L) : ℝ) + Module.finrank ℝ ↥(K ⊓ L) =
        Module.finrank ℝ K + Module.finrank ℝ L := by exact_mod_cast h1
    have h4 : (Module.finrank ℝ ↥(K ⊔ L) : ℝ) ≤ m := by exact_mod_cast h2
    linarith
  obtain ⟨f, hfW, hf⟩ := exists_orthonormal (K ⊓ L)
  refine ⟨projM f, ⟨projM_psd f, fun v => ?_, fun i => projM_diag f hf i⟩, ?_⟩
  · rw [projM_mulVec]
    exact Submodule.sum_mem _ (fun a _ => L.smul_mem _ (Submodule.mem_inf.mp (hfW a)).2)
  · have e1 : (projM f).trace = Module.finrank ℝ ↥(K ⊓ L) := projM_trace f hf
    have e2 : ∑ i, Z i i * projM f i i = ∑ a, ∑ i, Z i i * f a i ^ 2 := by
      simp only [projM, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => by ring))
    have e3 : ∑ i, ∑ j, Z i j * projM f i j = ∑ a, f a ⬝ᵥ (Z *ᵥ f a) := projM_quad f Z
    have hle : ∑ a, f a ⬝ᵥ (Z *ᵥ f a) ≤ κ * ∑ a, ∑ i, Z i i * f a i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _ => hK2 (f a) (Submodule.mem_inf.mp (hfW a)).1)
    unfold lag
    rw [e1, e2, e3]
    linarith

lemma lag_rank_one (κ : ℝ) (U : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (t : ℝ) :
    lag κ U (t • vecMulVec v v) = -U.trace + t * (v ⬝ᵥ (U *ᵥ v) - κ * ∑ i, U i i * v i ^ 2) := by
  have e2 : ∑ i, (t • vecMulVec v v) i i * U i i = t * ∑ i, U i i * v i ^ 2 := by
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e3 : ∑ i, ∑ j, (t • vecMulVec v v) i j * U i j = t * (v ⬝ᵥ (U *ᵥ v)) := by
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, dotProduct, mulVec,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  unfold lag
  rw [e2, e3]
  ring

theorem main (m : ℕ) (L : Submodule ℝ (Fin m → ℝ)) (κ : ℝ) (hκ : 1 < κ) :
    ∃ U : RMat m, U.PosSemidef ∧
      (∀ v : Fin m → ℝ, U.mulVec v ∈ L) ∧ (∀ i, U i i ≤ 1) ∧
      (κ • Matrix.diagonal (fun i => U i i) - U).PosSemidef ∧
      (Module.finrank ℝ L : ℝ) - (m : ℝ) / κ ≤ U.trace := by
  set s : ℝ := (Module.finrank ℝ L : ℝ) - (m : ℝ) / κ with hs
  have hmm := Sion.minimax' (E := Matrix (Fin m) (Fin m) ℝ) (F := Matrix (Fin m) (Fin m) ℝ)
    (β := EReal) (X := Xs L) (Y := Ys) (f := fun U Z => ((lag κ U Z : ℝ) : EReal))
    ⟨0, zero_mem_Xs L⟩ (convex_Xs L) (isCompact_Xs L)
    (fun Z _ => (continuous_coe_real_ereal.comp (lag_cont_U κ Z)).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun Z _ => (qc_affine (convex_Xs L) (fun U => lag κ U Z) (lag_affine_U κ Z)).1)
    convex_Ys
    (fun U _ => (continuous_coe_real_ereal.comp (lag_cont_Z κ U)).upperSemicontinuous.upperSemicontinuousOn _)
    (fun U _ => (qc_affine convex_Ys (fun Z => lag κ U Z) (lag_affine_Z κ U)).2)
  -- RHS ≤ -s
  have hR : (⨆ Z ∈ (Ys : Set (Matrix (Fin m) (Fin m) ℝ)), ⨅ U ∈ Xs L, ((lag κ U Z : ℝ) : EReal))
      ≤ ((-s : ℝ) : EReal) := by
    refine iSup₂_le fun Z hZ => ?_
    obtain ⟨U, hU, hUl⟩ := dual L κ hκ Z hZ
    exact iInf₂_le_of_le U hU (EReal.coe_le_coe_iff.mpr hUl)
  -- minimizer
  set φ : Matrix (Fin m) (Fin m) ℝ → EReal :=
    fun U => ⨆ Z ∈ (Ys : Set (Matrix (Fin m) (Fin m) ℝ)), ((lag κ U Z : ℝ) : EReal) with hφ
  have hφlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_biSup (fun Z _ => (continuous_coe_real_ereal.comp (lag_cont_U κ Z)).lowerSemicontinuous)
  obtain ⟨U, hU, hUmin⟩ := (hφlsc.lowerSemicontinuousOn (Xs L)).exists_isMinOn ⟨0, zero_mem_Xs L⟩
    (isCompact_Xs L)
  have hφU : φ U ≤ ((-s : ℝ) : EReal) := by
    calc φ U ≤ ⨅ V ∈ Xs L, φ V := le_iInf₂ fun V hV => hUmin hV
      _ = _ := hmm
      _ ≤ _ := hR
  have hall : ∀ Z ∈ (Ys : Set (Matrix (Fin m) (Fin m) ℝ)), lag κ U Z ≤ -s := by
    intro Z hZ
    have : ((lag κ U Z : ℝ) : EReal) ≤ φ U :=
      le_iSup₂ (f := fun Z (_ : Z ∈ (Ys : Set (Matrix (Fin m) (Fin m) ℝ))) => ((lag κ U Z : ℝ) : EReal)) Z hZ
    exact EReal.coe_le_coe_iff.mp (this.trans hφU)
  -- feasibility
  have hfeas : (κ • Matrix.diagonal (fun i => U i i) - U).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
        star_trivial, smul_eq_mul]
      rw [psd_symm hU.1 j i]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro v
      by_contra hneg
      push Not at hneg
      have h1 : v ⬝ᵥ ((Matrix.diagonal fun i => U i i) *ᵥ v) = ∑ i, U i i * v i ^ 2 := by
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hq : star v ⬝ᵥ ((κ • Matrix.diagonal (fun i => U i i) - U) *ᵥ v) =
          κ * ∑ i, U i i * v i ^ 2 - v ⬝ᵥ (U *ᵥ v) := by
        rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, h1]
      rw [hq] at hneg
      set c : ℝ := v ⬝ᵥ (U *ᵥ v) - κ * ∑ i, U i i * v i ^ 2 with hc
      have hcpos : 0 < c := by linarith
      set t : ℝ := (|U.trace| + |s| + 1) / c with ht
      have htpos : 0 ≤ t := by positivity
      have hZt : t • vecMulVec v v ∈ (Ys : Set (Matrix (Fin m) (Fin m) ℝ)) := by
        have := posSemidef_vecMulVec_self_star v
        simp only [star_trivial] at this
        exact this.smul htpos
      have h1 := hall _ hZt
      rw [lag_rank_one] at h1
      have h2 : t * c = |U.trace| + |s| + 1 := by
        rw [ht]; field_simp
      rw [← hc, h2] at h1
      have := le_abs_self U.trace
      have := neg_abs_le s
      linarith
  have h0 := hall 0 (PosSemidef.zero)
  have hl0 : lag κ U 0 = -U.trace := by simp [lag]
  rw [hl0] at h0
  exact ⟨U, hU.1, hU.2.1, hU.2.2, hfeas, by linarith⟩

end P2M_121a82d4

theorem solution (m : ℕ) (L : Submodule ℝ (Fin m → ℝ)) (κ : ℝ) (hκ : 1 < κ) :
  ∃ U : RMat m, U.PosSemidef ∧
    (∀ v : Fin m → ℝ, U.mulVec v ∈ L) ∧ (∀ i, U i i ≤ 1) ∧
    (κ • Matrix.diagonal (fun i => U i i) - U).PosSemidef ∧
    (Module.finrank ℝ L : ℝ) - (m : ℝ) / κ ≤ U.trace :=
  P2M_121a82d4.main m L κ hκ
