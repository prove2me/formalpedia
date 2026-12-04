-- Prove2me | solution 1 for GlobalTheory.EtaProduct.inertChar_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:05:05.186655+00:00
-- url     : https://prove2.me/submissions/5348cca1-44bc-41bf-be9a-da1b41329959

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_9c.hex_bb.Thm_GlobalTheory_EtaProduct_cA_incA
import Theorems.hex_2a.hex_6e.Thm_GlobalTheory_EtaProduct_sign_real
import Theorems.hex_30.hex_a7.Thm_GlobalTheory_EtaProduct_product
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_EtaProduct_split_real
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_5c.hex_7a.Thm_GlobalTheory_IdemSupport_cA_incA
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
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
theorem _root_.solution {η : (AE D)ˣ →* Circle} (hη : IsEtaTilde D η) {ε : AE D} (hε : IsHalfIdem D ε) (k : D.host.Eˣ)
    (hk : D.host.conj (k : D.host.E) = k) (hneg : (∏ τ, tauE D τ (k : D.host.E)).re < 0) :
    (inertChar η hε (Units.map (incA D).toMonoidHom k) : ℂ) = -1 := by
  have e := product hη hε k
  have hst : cA D (Units.map (incA D).toMonoidHom k : (AE D)ˣ) = (Units.map (incA D).toMonoidHom k : (AE D)ˣ) :=
    (cA_incA (k : D.host.E)).trans (congrArg (incA D) hk)
  rw [split_real hη hε _ hst, sign_real _ k.ne_zero hk hneg, Circle.coe_one] at e
  linear_combination -e
end GlobalTheory.EtaProduct
