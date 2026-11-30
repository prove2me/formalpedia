-- Prove2me | solution 1 for GlobalTheory.PhiGam.Count.exists_le_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:42.157797+00:00
-- url     : https://prove2.me/submissions/d6e0571e-3704-4232-85b6-ca12e989c841

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_88.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientMultiplicityShiftLatticeQuotientStatement
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityLatticeCountRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Count
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k U : Type} [Field k] [AddCommGroup U] [Module k U]
namespace GlobalTheory.PhiGam.Count
theorem _root_.solution (P Q : Submodule k U) [FiniteDimensional k (P.map Q.mkQ)] :
    ∃ F : Submodule k U, FiniteDimensional k F ∧ P ≤ F ⊔ Q := by
  obtain ⟨σ, hσ⟩ := Q.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ Q)
  refine ⟨(P.map Q.mkQ).map σ, inferInstance, fun p hp => ?_⟩
  refine Submodule.mem_sup.2 ⟨σ (Q.mkQ p), ⟨_, ⟨p, hp, rfl⟩, rfl⟩, p - σ (Q.mkQ p), ?_, by abel⟩
  have h : Q.mkQ (σ (Q.mkQ p)) = Q.mkQ p := LinearMap.congr_fun hσ _
  exact (Submodule.Quotient.eq _).mp h.symm
end GlobalTheory.PhiGam.Count
