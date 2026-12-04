-- Prove2me | solution 1 for GlobalTheory.EtaProduct.inertChar_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:19:45.545998+00:00
-- url     : https://prove2.me/submissions/cb376e49-a367-4dcb-a5b7-20224aa7d5ed

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_fa.hex_79.Thm_GlobalTheory_EtaProduct_proj_norm
import Theorems.hex_7f.hex_09.Thm_GlobalTheory_EtaProduct_eta_norm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_4a.hex_14.Thm_GlobalTheory_SplitScalar_cA_realIdem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.JoinChr
open GlobalTheory.WeilParts GlobalTheory.RatAut GlobalTheory.SplitScalar GlobalTheory.InertTrivial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.EtaProduct
theorem _root_.solution {η : (AE D)ˣ →* Circle} (hη : IsEtaTilde D η) {ε : AE D} (hε : IsHalfIdem D ε) (y : (AE D)ˣ) :
    inertChar η hε (y * Units.map (cA D).toMonoidHom y) = 1 := by
  have hc : cA D (1 - realIdem D - (ε + cA D ε)) = 1 - realIdem D - (ε + cA D ε) := by
    rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_one, cA_realIdem, (half_facts hε).2.2.2.2]
  exact (congrArg η (proj_norm (cA D) (inert_idem hε) hc y)).trans (eta_norm hη.2.2.1 _)
end GlobalTheory.EtaProduct
