-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.residue_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:53.029579+00:00
-- url     : https://prove2.me/submissions/ab7b7dba-12de-4c96-8321-e98f610361df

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
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Finite (ResidueField V)]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {S : Type*} [CommRing S] [IsLocalRing S] [Algebra V S]
    [IsLocalHom (algebraMap V S)] [Algebra.IsIntegral V S] (a : S) :
    ∃ f, 1 ≤ f ∧ a ^ Nat.card (ResidueField V) ^ f - a ∈ maximalIdeal S := by
  have hc : IsIntegral (ResidueField V) (residue S a) := by
    have : IsIntegral V (residue S a) :=
      (Algebra.IsIntegral.isIntegral (R := V) a).map (IsScalarTower.toAlgHom V S (ResidueField S))
    exact this.tower_top
  let F := IntermediateField.adjoin (ResidueField V) {residue S a}
  have : FiniteDimensional (ResidueField V) F := IntermediateField.adjoin.finiteDimensional hc
  have : Finite F := Module.finite_of_finite (ResidueField V)
  have := Fintype.ofFinite F
  refine ⟨Module.finrank (ResidueField V) F, Module.finrank_pos, ?_⟩
  have h := FiniteField.pow_card (⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩ : F)
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ResidueField V)] at h
  rw [← residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero]
  exact congrArg Subtype.val h
end GlobalTheory.SS.MaxUnr
