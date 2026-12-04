-- Prove2me | solution 1 for GlobalTheory.CentScal.exists_isCentAt_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:30:41.670607+00:00
-- url     : https://prove2.me/submissions/82aa6150-d7dd-4671-9ca2-29c4594e2154

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsCentAtScalar
import Theorems.hex_54.hex_b9.Thm_GlobalTheory_CentScal_mt_scalU
import Theorems.hex_fa.hex_ac.Thm_GlobalTheory_CentScal_scalU_mem_center
import Theorems.hex_0d.hex_7f.Thm_GlobalTheory_CentScal_scalU_mem_GfC
import Theorems.hex_1c.hex_f3.Thm_GlobalTheory_CentScal_scal_norm_one
import Theorems.hex_51.hex_94.Thm_GlobalTheory_CentScal_hom_scal
import Theorems.hex_fb.hex_52.Thm_GlobalTheory_CentScal_scal_supp
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_06.hex_74.Thm_GlobalTheory_PlaceVec_infPart_cA
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.CentScal
variable {D : D7}
namespace GlobalTheory.CentScal
theorem _root_.solution : ∀ (D : D7) (i : Fin D.R.m) (Q : Finset (Pl D.host.E)) (eQ : AE D), IsIdemSum eQ Q → ∀ ϖ : D.host.E, ϖ ≠ 0 → ∃ z : GA D (Vc D i), IsCentAt i Q z ∧ mt (Vc D i) z = Matrix.diagonal (fun _ => eQ * incA D ϖ⁻¹ + cA D eQ * cA D (incA D ϖ) + (1 - eQ - cA D eQ)) := by
  intro D i Q eQ hQ ϖ hϖ
  have he2 : eQ * eQ = eQ := GlobalTheory.PlaceVec.idemSum_mul_self hQ
  have hf2 : cA D eQ * cA D eQ = cA D eQ := by rw [← map_mul, he2]
  have hef : eQ * cA D eQ = 0 := hQ.2
  have hxw : incA D ϖ⁻¹ * incA D ϖ = 1 := by rw [← map_mul, inv_mul_cancel₀ hϖ, map_one]
  have hunit := scal_norm_one (cA D) cA_cA eQ (incA D ϖ⁻¹) (incA D ϖ) he2 hef hxw
  have hinf : infPart D (eQ * incA D ϖ⁻¹ + cA D eQ * cA D (incA D ϖ) + (1 - eQ - cA D eQ)) = 1 := by
    have h0 : infPart D eQ = 0 := GlobalTheory.PlaceVec.idemSum_infPart hQ
    have h0' : infPart D (cA D eQ) = 0 := GlobalTheory.PlaceVec.infPart_cA h0
    exact hom_scal (infPart D) _ _ _ _ h0 h0'
  refine ⟨scalU (Vc D i) _ hunit, ⟨scalU_mem_center _ _ hunit, scalU_mem_GfC _ _ hunit hinf, eQ, hQ, ?_⟩,
    mt_scalU _ _ hunit⟩
  intro k l
  rw [mt_scalU]
  by_cases hkl : k = l
  · subst hkl
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact scal_supp _ _ _ _ he2 hf2 hef
  · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hkl, Matrix.one_apply_ne hkl, sub_zero, mul_zero]
end GlobalTheory.CentScal
