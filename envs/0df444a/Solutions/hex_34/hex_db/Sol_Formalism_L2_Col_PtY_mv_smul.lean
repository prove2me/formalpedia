-- Prove2me | solution 1 for Formalism.L2.Col.PtY.mv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:14.176598+00:00
-- url     : https://prove2.me/submissions/f19e10f4-699b-4332-846a-01d3155b7b2e

import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Definitions.hex_01.hex_e9.Def_Formalism_LocalToGlobal_Columns_DilYStab
import Theorems.hex_9e.hex_d5.Thm_Formalism_L2_Col_PtY_mv_pos
import Theorems.hex_3d.hex_20.Thm_Formalism_L2_Col_PtY_mv_neg
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_28.hex_22.Thm_Formalism_L2_Col_DecoF_mv_neg
import Theorems.hex_7f.hex_47.Thm_Formalism_L2_Col_DecoF_mv_pos
import Theorems.hex_26.hex_89.Thm_Formalism_L2_Col_DecoF_mv_smul
import Theorems.hex_a0.hex_86.Thm_Formalism_L2_Col_DecoSet_SameOn_of_smul
import Theorems.hex_e6.hex_77.Thm_Formalism_L2_Col_DecoSet_SameOn_smul
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {u : Pr.Word} {m2 j : ℕ}
attribute [local instance] ptYAct
namespace Formalism.L2.Col
namespace PtY
theorem _root_.solution {b : L.β j} (g : ((chFY W sel mu cst L u m2 j).mem b).G) (x : PtY W cst L u m2 j b)
    (d' : DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs) :
    PtY.mv (((chFY W sel mu cst L u m2 j).mem b).actD.toSMul.smul g x) (grpDeco g • d') =
      ((chFY W sel mu cst L u m2 j).mem b).actD.toSMul.smul g (x.mv d') := by
  by_cases h : DecoSet.SameOn (rowSG Pr sel mu) x.deco d'
  · rw [PtY.mv_pos h, PtY.mv_pos (show DecoSet.SameOn (rowSG Pr sel mu)
      (PtY.deco (((chFY W sel mu cst L u m2 j).mem b).actD.toSMul.smul g x)) (grpDeco g • d') from h.smul _)]
    apply Subtype.ext
    apply Prod.ext
    · exact DecoF.mv_smul (FrmG.incl (L.levG j b) (L.levQ j b) g) x.1.1 d'
    · rfl
  · rw [PtY.mv_neg h, PtY.mv_neg (fun h' : DecoSet.SameOn (rowSG Pr sel mu)
      (PtY.deco (((chFY W sel mu cst L u m2 j).mem b).actD.toSMul.smul g x)) (grpDeco g • d') => h (DecoSet.SameOn.of_smul _ h'))]
end PtY
end Formalism.L2.Col
