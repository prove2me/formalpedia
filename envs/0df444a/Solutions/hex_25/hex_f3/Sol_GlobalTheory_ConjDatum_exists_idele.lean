-- Prove2me | solution 1 for GlobalTheory.ConjDatum.exists_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:54.793186+00:00
-- url     : https://prove2.me/submissions/aa8ee46c-1eb7-4f49-98e0-1b755a3aa8b7

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_da.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelFourierTransformAutAndHomogeneous
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ce.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjFourierCoefficientsConjugateTuples
import Theorems.hex_1b.hex_c1.Thm_GlobalTheory_ConjDatum_exists_idele_at
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjDatum
variable {D : D7}
namespace GlobalTheory.ConjDatum
theorem _root_.solution (χ : (AE D)ˣ →* Circle) (χH : Formalism.L2.Host.HChar D.host.E) (hχ : ChrEq χ χH) (Q : Finset (Pl D.host.E))
    (ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (hξ : ∀ PP ∈ Q, IsRes χH PP (ξ PP))
    (he : ∀ PP ∈ Q, ∃ e : AE D, Formalism.L2.NTheta.IsIdemAt e PP) (v : ∀ PP ∈ Q, (kP PP)ˣ) :
    ∃ s : (AE D)ˣ, ((χ s : Circle) : ℂ) = ∏ PP ∈ Q.attach, ((ξ PP.1 (v PP.1 PP.2) : ℂˣ) : ℂ) := by
  have key : ∀ PP : {x // x ∈ Q}, ∃ s : (AE D)ˣ, ((χ s : Circle) : ℂ) = ((ξ PP.1 (v PP.1 PP.2) : ℂˣ) : ℂ) := fun PP =>
    (he PP.1 PP.2).elim fun _ h => (exists_idele_at h (v PP.1 PP.2)).imp fun _ hs => hs χ χH _ hχ (hξ PP.1 PP.2)
  choose s hs using key
  refine ⟨∏ PP ∈ Q.attach, s PP, ?_⟩
  rw [map_prod]
  refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun PP _ => hs PP)
end GlobalTheory.ConjDatum
