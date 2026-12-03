-- Prove2me | solution 1 for GlobalTheory.BranchPurity.not_isField_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:43:48.465407+00:00
-- url     : https://prove2.me/submissions/aed21e3d-4a7c-4577-8ece-3417b051a49f

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
import Definitions.hex_4a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPrimeTensorIsDomainIsIntegrallyClosedFaithfulS
import Definitions.hex_cf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeOfHeightOne
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfEtalePuncturedStatement
import Definitions.hex_ea.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFractionFieldOfEtaleHeightOne
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_ef.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleHeightOneOfRegularLocalRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.BranchPurity
namespace GlobalTheory.BranchPurity
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (hp : p ≠ ⊥) : ¬ IsField (Localization.AtPrime p) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
  intro h
  apply hp
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  exact (Ideal.map_eq_bot_iff_of_injective hinj).mp h
end GlobalTheory.BranchPurity
