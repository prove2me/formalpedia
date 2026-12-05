-- Prove2me | solution 1 for GlobalTheory.UnramIdem.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:28:35.818697+00:00
-- url     : https://prove2.me/submissions/5eba7acc-f16b-4312-948e-4bcd0d84fca5

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_UnramIdem_aeval_teich
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l} {ι : Type} [Fintype ι] (emb : ι → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1))
theorem solution (hcard : Module.finrank ℚ_[l] ↥(K0 K) ≤ Fintype.card ι)
    [FiniteDimensional ℚ_[l] ↥(K0 K)] {c : ↥(K0 K)} {M : ℕ} (hM : 0 < M) (hc : c ^ M = 1)
    {o : ι → ↥(OL LL)} (ho : ∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c)
    (hu : ∀ i j, i ≠ j → IsUnit (o i - o j)) {xb : OCb l} (hx : IsTiltOf (c : Om l) M xb) :
    ∃ u : (ι → ↥(OL LL)) →ₐ[↥(OL LL)] RA LL,
      u o = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l xb := by
  have hi : IsIntegral ℤ_[l] c := IsIntegral.of_pow hM (by rw [hc]; exact isIntegral_one)
  have : Module.IsTorsionFree ℤ_[l] ↥(K0 K) := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] ↥(K0 K)]
    exact (algebraMap ℚ_[l] ↥(K0 K)).injective.comp (IsFractionRing.injective ℤ_[l] ℚ_[l]))
  have hmon := minpoly.monic hi
  refine exists_lift hu ((minpoly ℤ_[l] c).map (algebraMap ℤ_[l] ↥(OL LL))) (hmon.map _) ?_
    (fun i => ?_) _ ?_
  · rw [hmon.natDegree_map, ← hmon.natDegree_map (algebraMap ℤ_[l] ℚ_[l]),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[l] hi]
    exact (minpoly.natDegree_le c).trans hcard
  · rw [eval_map_algebraMap]
    apply Subtype.ext
    have h1 := aeval_algHom_apply (OL LL).val (o i) (minpoly ℤ_[l] c)
    have h2 := aeval_algHom_apply ((emb i).restrictScalars ℤ_[l]) c (minpoly ℤ_[l] c)
    rw [minpoly.aeval, map_zero] at h2
    refine h1.symm.trans ?_
    rw [show (OL LL).val (o i) = emb i c from ho i]
    exact h2
  · rw [aeval_map_algebraMap]
    have h1 := aeval_algHom_apply (Algebra.TensorProduct.includeRight : Ainf l →ₐ[ℤ_[l]] RA LL)
      (WittVector.teichmuller l xb) (minpoly ℤ_[l] c)
    rw [aeval_teich hM hx _ (minpoly.isIntegrallyClosed_dvd hi (by simp [hc])), map_zero] at h1
    · exact h1
    · have h2 := aeval_algHom_apply ((K0 K).val.restrictScalars ℤ_[l]) c (minpoly ℤ_[l] c)
      rw [minpoly.aeval, map_zero] at h2
      exact h2
