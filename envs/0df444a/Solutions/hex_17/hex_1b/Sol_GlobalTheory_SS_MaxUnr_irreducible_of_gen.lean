-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.irreducible_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:45:15.190918+00:00
-- url     : https://prove2.me/submissions/9b79b574-605d-4c76-aa45-5067bd1c8c46

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_SS_MaxUnr_isLocalRing_of_isIntegral
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_SS_MaxUnr_isLocalHom_of_injective
import Theorems.hex_12.hex_5a.Thm_GlobalTheory_SS_MaxUnr_isIntegral_of_gen
import Theorems.hex_b2.hex_7a.Thm_GlobalTheory_SS_MaxUnr_maximalIdeal_of_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {S : Type} [CommRing S] [IsDomain S] [Algebra V S] [FaithfulSMul V S]
    (hS : Algebra.adjoin V (Teich (Nat.card (ResidueField V)) S) = ⊤) {π : V} (hπ : Irreducible π) :
    Irreducible (algebraMap V S π) := by
  have hI := isIntegral_of_gen hS
  have hloc : IsLocalRing S := isLocalRing_of_isIntegral (V := V) S
  have : IsLocalHom (algebraMap V S) :=
    isLocalHom_of_injective (Algebra.ofId V S) (FaithfulSMul.algebraMap_injective V S)
  have hm := maximalIdeal_of_gen hS
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hm
  have h0 : algebraMap V S π ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective V S)]
    exact hπ.ne_zero
  refine Prime.irreducible ((Ideal.span_singleton_prime h0).1 ?_)
  rw [hm]; infer_instance
end GlobalTheory.SS.MaxUnr
