-- Prove2me | solution 1 for GlobalTheory.DetIntUnit.det_finM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T05:00:21.657693+00:00
-- url     : https://prove2.me/submissions/88a20413-2b6f-48f1-abda-ddccfb64650b

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DetIntegralUnitIdeleOfIntegralFinitePart
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DetIntUnit
namespace GlobalTheory.DetIntUnit
theorem _root_.solution (D : D7) (V : HSp D) (n : ℕ) (hn : V.rank = n) (g : GA D V) :
    (finM V hn g).det = toEAf D (Formalism.L2.Theta.mt V g).det := by
  unfold finM
  rw [Matrix.det_reindex_self, RingHom.map_det]
  rfl
end GlobalTheory.DetIntUnit
