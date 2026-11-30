-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_value_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:49.497603+00:00
-- url     : https://prove2.me/submissions/7ddc2ba0-de40-473a-93f0-9ec07fd10120

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Theorems.hex_8c.hex_ae.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_bf_conj
import Theorems.hex_cd.hex_90.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_entry_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (s : A →+* A)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s}
variable (hs : ∀ z, s (s z) = z) (hR : ∀ r, s (algebraMap R A r) = algebraMap R A r)
  (t : A →ₗ[R] R) (ht : ∀ r, t (algebraMap R A r) = r) (hfix : ∀ z, s z = z → algebraMap R A (t z) = z)
  {θ : A} (hθ : IsUnit θ) (hsθ : s θ = -θ) (h2 : IsUnit (2 : A))
include hs ht hfix hθ hsθ h2
namespace GlobalTheory.CompanionTheory.SW.HermDiagonal
theorem _root_.solution [Nonempty ι] {S : Matrix ι ι A} (hS : cT s S = S) (hdet : IsUnit S.det)
    (m : MaximalSpectrum R) : ∃ x, t (bf s S x x) ∉ m.asIdeal := by
  by_contra hcon
  push_neg at hcon
  set I : Ideal A := m.asIdeal.map (algebraMap R A) with hI
  have hv : ∀ x, bf s S x x ∈ I := fun x => by
    rw [← hfix _ (bf_conj hs hS x x)]
    exact Ideal.mem_map_of_mem _ (hcon x)
  have hent := entry_mem I hθ hsθ h2 S hv
  have hzero : S.map (Ideal.Quotient.mk I) = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hent i j)
  have hu : IsUnit (Ideal.Quotient.mk I S.det) := hdet.map _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hzero, Matrix.det_zero, isUnit_zero_iff] at hu
  have htop : I = ⊤ :=
    (Ideal.eq_top_iff_one I).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one]; exact hu.symm))
  have h1 : (1 : A) ∈ (m.asIdeal • ⊤ : Submodule R A) := by
    rw [Ideal.smul_top_eq_map, ← hI, htop]
    trivial
  have h3 : ∀ z ∈ (m.asIdeal • ⊤ : Submodule R A), t z ∈ m.asIdeal := fun z hz => by
    refine Submodule.smul_induction_on hz (fun r hr n _ => ?_) (fun a b ha hb => ?_)
    · rw [map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · rw [map_add]
      exact Ideal.add_mem _ ha hb
  have h4 := h3 1 h1
  rw [← map_one (algebraMap R A), ht] at h4
  exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 h4)
end GlobalTheory.CompanionTheory.SW.HermDiagonal
