-- Prove2me | solution 1 for GlobalTheory.EqCovol.SameSpace.exists_inv_mul_mem_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T06:39:35.264634+00:00
-- url     : https://prove2.me/submissions/ac9f9907-5d3f-474b-8dc7-66d263eed4c3

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_b2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsAdelicMatrix
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_e4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjIsometryFlagDomainGroupNeZero
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Definitions.hex_61.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexComapPairOfDenseImage
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSelfDualTraceFormStatement
import Definitions.hex_fd.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcmStatement
import Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceDetEqOneOfThreeLeStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagDomainDataOfFiniteIndexSubgroupStatement
import Definitions.hex_4e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjEqOfPowEqStatement
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqSelfDualLatticesSameHermitianSpace
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_EqCovol_SameSpace_isU_emb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_7a.Thm_GlobalTheory_AdLat_inv_mulVec_mem_hat
import Theorems.hex_dd.hex_49.Thm_GlobalTheory_LevelQuotUnram_isUnit_nat
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_MatchTerm_Cl_cong
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_b2.hex_f8.Thm_GlobalTheory_UTrans_Calc_isU_mul
import Theorems.hex_d2.hex_48.Thm_GlobalTheory_UTrans_StrongApprox_exists_of_cong
import Theorems.hex_54.hex_4c.Thm_GlobalTheory_UTrans_StrongApprox_isUnit_nat
import Theorems.hex_23.hex_09.Thm_GlobalTheory_UTrans_StrongApprox_natCast_smul_mem
import Theorems.hex_8e.hex_a0.Thm_GlobalTheory_UTrans_StrongApprox_strong_approximation
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox GlobalTheory.AdLat
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.SameSpace
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable {F} (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E)
variable [NumberField E] {L : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG)
  (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
variable (hrk : Module.finrank F E = 2) (hG : IsHerm (c : E →+* E) G)
  (hiso : ∃ z : Fin n → E, z ≠ 0 ∧ hf (c : E →+* E) G z z = 0)
include hL hsp hrk hG hiso
namespace GlobalTheory.EqCovol.SameSpace
theorem _root_.solution {M : ℕ} (hM : 0 < M) {s : GL (Fin n) (RA F E)}
    (hs : IsU (sgA c) ((emb F).mapMatrix G) s.1) (hd : s.1.det = 1) :
    ∃ γ : GL (Fin n) E, IsU (c : E →+* E) G γ.1 ∧ (embGL F γ)⁻¹ * s ∈
      cong (sgA c) ((emb F).mapMatrix G) (hat F (L : Set (Fin n → E))) M := by
  obtain ⟨γ, h1, h2, h3⟩ := strong_approximation F E c n G hrk hG hiso L hL hsp s hs hd M hM
  let δ : GL (Fin n) E := GeneralLinearGroup.mkOfDetNeZero γ (by rw [h2]; exact one_ne_zero)
  have e : ((embGL F δ⁻¹)⁻¹ * s).1 = (emb F).mapMatrix γ * s.1 := by rw [map_inv, inv_inv]; rfl
  have hdet : ((embGL F δ⁻¹)⁻¹ * s).1.det = 1 := by
    rw [e, det_mul, hd, ← RingHom.map_det, h2, map_one, mul_one]
  obtain ⟨B, hB, eB⟩ := exists_of_cong (H := hat F (L : Set (Fin n → E))) (isUnit_nat F hM)
    (A := (emb F).mapMatrix γ * s.1 - 1) fun z hz => by
      obtain ⟨w, hw, e⟩ := h3 z hz
      exact ⟨w, hw, by rw [sub_mulVec, one_mulVec]; exact sub_eq_of_eq_add' e⟩
  have eB' : ((embGL F δ⁻¹)⁻¹ * s).1 = 1 + (M : RA F E) • B := by rw [e, ← eB, add_sub_cancel]
  refine ⟨δ⁻¹, isU_inv (a := δ) h1, by rw [e]; exact isU_mul ((isU_emb c G).2 h1) hs, hdet, ?_, B, hB, eB'⟩
  refine inv_mulVec_mem_hat F E n L _ c hL hsp ?_ (by rw [hdet, map_one, mul_one])
  rw [eB']
  exact add_mem (one_mem (stab _)) (natCast_smul_mem _ hB)
end GlobalTheory.EqCovol.SameSpace
