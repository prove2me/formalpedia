-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.exists_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:47.934719+00:00
-- url     : https://prove2.me/submissions/931b1fb3-5319-4cda-97a1-a1accee2c5b7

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
import Theorems.hex_a5.hex_11.Thm_GlobalTheory_SS_MaxUnr_one_lt_card
import Theorems.hex_f3.hex_0a.Thm_GlobalTheory_SS_MaxUnr_isIntegral_of_teich
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_SS_MaxUnr_isLocalHom_of_injective
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SS_MaxUnr_residue_teich
import Theorems.hex_70.hex_a1.Thm_GlobalTheory_SS_MaxUnr_faithful_sub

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
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra V Ω] [FaithfulSMul V Ω]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution [IsLocalRing (integralClosure V Ω)] (a : integralClosure V Ω) :
    ∃ t ∈ Teich (Nat.card (ResidueField V)) (integralClosure V Ω),
      a - t ∈ maximalIdeal (integralClosure V Ω) := by
  have := faithful_sub (integralClosure V Ω)
  have : IsLocalHom (algebraMap V (integralClosure V Ω)) :=
    isLocalHom_of_injective (Algebra.ofId V _) (FaithfulSMul.algebraMap_injective V _)
  obtain ⟨f, hf, h⟩ := residue_teich (V := V) a
  set q := Nat.card (ResidueField V) with hq
  have hm : (X ^ q ^ f - X : (integralClosure V Ω)[X]).Monic := by
    refine monic_X_pow_sub (lt_of_le_of_lt degree_X_le ?_)
    exact_mod_cast Nat.one_lt_pow (by omega) (one_lt_card (V := V))
  have hs : (X ^ q ^ f - X : (integralClosure V Ω)[X]).Splits := by
    refine Polynomial.Splits.of_splits_map_of_injective (i := (integralClosure V Ω).val.toRingHom)
      Subtype.val_injective (IsAlgClosed.splits _) fun b hb => ?_
    have hb' := isRoot_of_mem_roots hb
    have : b ∈ Teich q Ω := ⟨f, hf, by simpa [sub_eq_zero] using hb'⟩
    exact ⟨⟨b, isIntegral_of_teich one_lt_card this⟩, rfl⟩
  have h1 : (X ^ q ^ f - X : (integralClosure V Ω)[X]).eval a ∈ maximalIdeal (integralClosure V Ω) := by
    simpa using h
  rw [hs.eval_eq_prod_roots_of_monic hm] at h1
  obtain ⟨c, hc, hcm⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance _).1 h1
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hc
  exact ⟨t, ⟨f, hf, by simpa [sub_eq_zero] using isRoot_of_mem_roots ht⟩, hcm⟩
end GlobalTheory.SS.MaxUnr
