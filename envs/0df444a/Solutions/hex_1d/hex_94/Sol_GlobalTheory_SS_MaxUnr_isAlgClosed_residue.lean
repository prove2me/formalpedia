-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.isAlgClosed_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:52.333124+00:00
-- url     : https://prove2.me/submissions/ffb3d10b-83c8-4141-9095-c5f07db4afb2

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
import Theorems.hex_12.hex_5a.Thm_GlobalTheory_SS_MaxUnr_isIntegral_of_gen
import Theorems.hex_37.hex_5a.Thm_GlobalTheory_SS_MaxUnr_gen_adjoin
import Theorems.hex_2b.hex_92.Thm_GlobalTheory_SS_MaxUnr_exists_teich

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
theorem _root_.solution [IsLocalRing (integralClosure V Ω)]
    [IsLocalRing (Algebra.adjoin V (Teich (Nat.card (ResidueField V)) Ω))] :
    IsAlgClosed (ResidueField (Algebra.adjoin V (Teich (Nat.card (ResidueField V)) Ω))) := by
  set R := Algebra.adjoin V (Teich (Nat.card (ResidueField V)) Ω) with hR
  have hRI : Algebra.IsIntegral V R := isIntegral_of_gen (gen_adjoin subset_rfl)
  have hle : R ≤ integralClosure V Ω := Algebra.adjoin_le fun t ht => isIntegral_of_teich one_lt_card ht
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨P, hP, hd, hPm⟩ := lifts_and_natDegree_eq_and_monic (f := residue R)
    (p := p) (map_surjective _ residue_surjective _) hp
  have hdeg : P.degree ≠ 0 := by
    have := hi.natDegree_pos
    exact (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective Ω (R := R) Subtype.val_injective P hdeg
  have hαi : IsIntegral V α := isIntegral_trans (A := R) α ⟨P, hPm, hα⟩
  obtain ⟨t, ⟨f, hf, ht⟩, hαt⟩ := exists_teich (⟨α, hαi⟩ : integralClosure V Ω)
  let t' : R := ⟨t, Algebra.subset_adjoin ⟨f, hf, congrArg Subtype.val ht⟩⟩
  let ι : R →+* integralClosure V Ω := (Subalgebra.inclusion hle).toRingHom
  refine ⟨residue R t', ?_⟩
  rw [← hP, eval_map_apply, residue_eq_zero_iff]
  have h0 : (P.map ι).eval ⟨α, hαi⟩ = 0 := by
    apply Subtype.val_injective
    have := eval_map_apply (p := P.map ι) (integralClosure V Ω).val.toRingHom ⟨α, hαi⟩
    refine this.symm.trans ?_
    rw [Polynomial.map_map, eval_map]
    exact hα
  have h1 := Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ (P.map ι)) hαt
  rw [h0, zero_sub, neg_mem_iff, show t = ι t' from rfl, eval_map_apply] at h1
  exact fun hu => h1 (hu.map ι)
end GlobalTheory.SS.MaxUnr
