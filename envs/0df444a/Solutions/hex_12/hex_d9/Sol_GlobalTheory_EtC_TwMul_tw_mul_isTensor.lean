-- Prove2me | solution 1 for GlobalTheory.EtC.TwMul.tw_mul_isTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:43:01.695634+00:00
-- url     : https://prove2.me/submissions/99ef2445-5eda-4c5e-8e3e-295ba35c5bf0

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Definitions.hex_ef.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroTensorOfDegreeZeroComplexesStatement
import Definitions.hex_13.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistGeneratorTmulOrderLocallyStatement
import Definitions.hex_9a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateTwistMulDegreeZeroHomStatement
import Definitions.hex_28.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallySurjectiveStatement
import Definitions.hex_bf.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallyInjectiveStatement
import Definitions.hex_8e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorOfCompatIsIsoTargetStatement
import Definitions.hex_77.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulIsTensorPairing
import Theorems.hex_d2.hex_c9.Thm_GlobalTheory_EtC_TwMul_secMap_comp
import Theorems.hex_fd.hex_78.Thm_GlobalTheory_EtC_TwMul_secMap_id
import Theorems.hex_50.hex_55.Thm_GlobalTheory_T_bigEtaleModuleSheaf_mono_epi_iff_sections
import Theorems.hex_28.hex_c7.Thm_GlobalTheory_T_exists_isTensor_etaleSheafComplexPairing
import Theorems.hex_cb.hex_39.Thm_GlobalTheory_T_exists_tateTwist_mul_degreeZero_hom
import Theorems.hex_08.hex_d3.Thm_GlobalTheory_T_isTensor_of_compat_isIso_target
import Theorems.hex_69.hex_ad.Thm_GlobalTheory_T_isTensor_universal_property
import Theorems.hex_ed.hex_02.Thm_GlobalTheory_T_isZero_tensor_of_degree_zero_complexes
import Theorems.hex_eb.hex_12.Thm_GlobalTheory_T_tateTwistGenerator_tmul_order_locally
import Theorems.hex_31.hex_7d.Thm_GlobalTheory_T_tateTwist_mul_degreeZero_locally_injective
import Theorems.hex_a9.hex_81.Thm_GlobalTheory_T_tateTwist_mul_degreeZero_locally_surjective
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwMul
namespace GlobalTheory.EtC.TwMul
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (i j k : ℤ), i + j = k → ∃ μ : Pair (sgl (tw q i)) (sgl (tw q j)) (sgl (tw q k)), μ.IsTensor ∧ ∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)), μ.mul U 0 0 0 (add_zero 0) (Sec.map (sglι _) (twGen i ζ)) (Sec.map (sglι _) (twGen j ζ)) = Sec.map (sglι _) (twGen k ζ) := by
  intro q _ i j k hk
  obtain ⟨K, τ, hτ⟩ := GlobalTheory.T.exists_isTensor_etaleSheafComplexPairing (ZMod q) (sgl (tw q i)) (sgl (tw q j))
  have hzK : ∀ w : ℤ, w ≠ 0 → IsZero (K.X w) :=
    GlobalTheory.T.isZero_tensor_of_degree_zero_complexes (ZMod q) τ hτ (fun s hs => HomologicalComplex.isZero_single_obj_X _ _ _ _ hs)
      (fun t ht => HomologicalComplex.isZero_single_obj_X _ _ _ _ ht)
  obtain ⟨φ, hφ⟩ := GlobalTheory.T.exists_tateTwist_mul_degreeZero_hom q i j k hk τ
  have hsurj := GlobalTheory.T.tateTwist_mul_degreeZero_locally_surjective q i j k hk τ hτ φ hφ
  have hinj := GlobalTheory.T.tateTwist_mul_degreeZero_locally_injective q i j k hk (GlobalTheory.T.tateTwistGenerator_tmul_order_locally q i j) τ hτ φ hφ
  have hM := GlobalTheory.T.bigEtaleModuleSheaf_mono_epi_iff_sections (ZMod q) φ
  haveI : Mono φ := hM.2.1.2 hinj
  haveI : Epi φ := hM.2.2.1.2 hsurj
  haveI : IsIso φ := isIso_of_mono_of_epi φ
  let u : K ⟶ sgl (tw q k) := HomologicalComplex.mkHomToSingle (inv φ) (fun a ha => (hzK a (by simp at ha; omega)).eq_of_src _ _)
  have hu0 : u.f 0 = inv φ ≫ sglι (tw q k) := HomologicalComplex.mkHomToSingle_f _ _
  haveI : ∀ w, IsIso (u.f w) := by
    intro w
    by_cases hw : w = 0
    · subst hw; rw [hu0]; unfold sglι; exact IsIso.comp_isIso' inferInstance (Iso.isIso_inv _)
    · exact ⟨⟨0, (hzK w hw).eq_of_src _ _, (HomologicalComplex.isZero_single_obj_X _ _ _ _ hw).eq_of_src _ _⟩⟩
  haveI : IsIso u := HomologicalComplex.Hom.isIso_of_components u
  obtain ⟨ν, hν⟩ := (GlobalTheory.T.isTensor_universal_property (ZMod q) τ hτ).2.2 u
  refine ⟨ν, GlobalTheory.T.isTensor_of_compat_isIso_target (ZMod q) τ ν u inferInstance hν hτ, fun U ζ => ?_⟩
  have h := hν U 0 0 0 (add_zero 0) (Sec.map (sglι _) (twGen i ζ)) (Sec.map (sglι _) (twGen j ζ))
  simp only [HomologicalComplex.id_f, secMap_id] at h
  rw [← h, ← hφ, hu0, secMap_comp, ← secMap_comp φ (inv φ), IsIso.hom_inv_id, secMap_id]
end GlobalTheory.EtC.TwMul
