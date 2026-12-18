-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.sphComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:19.300539+00:00
-- url     : https://prove2.me/submissions/746d9e5f-785d-461b-bb5b-3d460eb6a1a6

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_69.hex_47.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Heckecomm
import Definitions.hex_f3.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsCompactMaximalPairPlace
import Theorems.hex_45.hex_de.Thm_PositivityTheory_Rg_BcB_F_Idem_biInv
import Theorems.hex_34.hex_30.Thm_PositivityTheory_Rg_BcB_F_Idem_mconv_eq_conv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_aa.hex_70.Thm_Formalism_UG_Final_CartanDecomp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_bb.hex_3b.Thm_Formalism_UG_P_heckecomm_gelfand
import Theorems.hex_d5.hex_82.Thm_Formalism_UG_P_heckecomm_tr_dc
import Theorems.hex_e1.hex_ff.Thm_Formalism_UG_P_heckecomm_tr_mem
import Theorems.hex_64.hex_ea.Thm_Formalism_UG_P_heckecomm_tr_mul
import Theorems.hex_14.hex_05.Thm_Formalism_UG_P_heckecomm_tr_tr
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open Idem
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution : SphComm := by
  intro E _ _ _ a b w f f' hf hf'
  let θ : GLw a w × GLw b w → GLw a w × GLw b w := fun x => (Formalism.UG.P.heckecomm_tr x.1, Formalism.UG.P.heckecomm_tr x.2)
  rw [mconv_eq_conv hf hf', mconv_eq_conv hf' hf]
  refine Formalism.UG.P.heckecomm_gelfand (K2 a b w) θ (fun x y => Prod.ext (Formalism.UG.P.heckecomm_tr_mul _ _)
    (Formalism.UG.P.heckecomm_tr_mul _ _)) (fun x => Prod.ext (Formalism.UG.P.heckecomm_tr_tr _) (Formalism.UG.P.heckecomm_tr_tr _))
    (fun x hx => ⟨Formalism.UG.P.heckecomm_tr_mem (Ov E w) _ hx.1, Formalism.UG.P.heckecomm_tr_mem (Ov E w) _ hx.2⟩)
    (fun g => ?_) f f' (biInv hf) (biInv hf')
  obtain ⟨a₁, b₁, e₁⟩ := Formalism.UG.P.heckecomm_tr_dc Formalism.UG.Final.CartanDecomp E w a g.1
  obtain ⟨a₂, b₂, e₂⟩ := Formalism.UG.P.heckecomm_tr_dc Formalism.UG.Final.CartanDecomp E w b g.2
  exact ⟨⟨((a₁ : GLw a w), (a₂ : GLw b w)), ⟨a₁.2, a₂.2⟩⟩, ⟨((b₁ : GLw a w), (b₂ : GLw b w)), ⟨b₁.2, b₂.2⟩⟩, Prod.ext e₁ e₂⟩
end PositivityTheory.Rg.BcB.F
