-- Prove2me | solution 1 for GlobalTheory.Mem.Top.ColOwe.colLay_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:36:00.373894+00:00
-- url     : https://prove2.me/submissions/6b54f6f9-b583-4cc9-b09c-ac6f1213c990

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_1d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NoRamifiedNorm
import Definitions.hex_69.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeUOperatorRationalInvertibleRamifiedFormsStatement
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DGamDvdOfMinkMult
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRangeOfPowG
import Theorems.hex_3b.hex_68.Thm_GlobalTheory_Mem_Top_ColOwe_psi0Rat
import Theorems.hex_d8.hex_48.Thm_GlobalTheory_Mem_Top_ColOwe_dGamChoice_of_lcm
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_11.hex_dd.Thm_Formalism_L2_Herm_JoinTied_piG_lev
import Theorems.hex_42.hex_e8.Thm_Formalism_L2_Herm_JoinTied_piT_lev
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_40.hex_9b.Thm_GlobalTheory_Mem_ErrTies_exists_errX
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_83.hex_b4.Thm_GlobalTheory_T_heckeUOperator_rational_invertible_ramifiedForms
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.ColOwe
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Mem.Top.ColOwe
theorem _root_.solution (X : Stages) (hX : Nonempty (PreX X.B.toPre))
    (hDG : ∀ u μ, (X.C.chTw u μ).DGam = GlobalTheory.Mem.Col2.DGam X.B.fields.E X.B.R)
    (H : Formalism.L2.Herm.ColsHermS X.toD7) (T : ∀ u, Forms0 X.toD7 u) (hJ : ∀ u, Joint0 H.base.lev0 u (T u)) :
    ColLay X.toD7 H.base.lev0 (errOf H) where
  piG_lev := (GlobalTheory.Mem.ErrTies.exists_errX X.toD7 H).choose_spec.2.2.2.1
  piT_lev := (GlobalTheory.Mem.ErrTies.exists_errX X.toD7 H).choose_spec.2.2.2.2.1
  seen := (GlobalTheory.Mem.ErrTies.exists_errX X.toD7 H).choose_spec.2.2.2.2.2.1
  tauOf := (GlobalTheory.Mem.ErrTies.exists_errX X.toD7 H).choose_spec.2.2.2.2.2.2
  one u μ := by
    have h0 : (X.C.chTw X.B.u₀ X.C.mu0).DGam = (X.C.mem X.B.u₀).C.DGam :=
      congrArg (fun c => c.DGam) (X.C.memberColumns_twistedChain_base X.B.u₀)
    exact (hDG u μ).trans ((hDG X.B.u₀ X.C.mu0).symm.trans h0)
  mink := dGamChoice_of_lcm X hDG
  atT := GlobalTheory.T.heckeUOperator_rational_invertible_ramifiedForms X hX H T hJ (fun u => psi0Rat X T u)
end GlobalTheory.Mem.Top.ColOwe
