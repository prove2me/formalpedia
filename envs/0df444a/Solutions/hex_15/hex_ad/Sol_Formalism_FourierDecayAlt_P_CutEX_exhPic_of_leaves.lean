-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.exhPic_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:36:51.875005+00:00
-- url     : https://prove2.me/submissions/cc81803a-1c8a-4f12-8ae7-daa20caa77bb

import Definitions.hex_75.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransport
import Definitions.hex_4b.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsCompactCutoffCoefficient
import Definitions.hex_c8.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleOfRange
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c1.hex_68.Def_Formalism_DoubleCosetMeasures_Statement
import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX
namespace Formalism.FourierDecayAlt.P.CutEX
theorem _root_.solution (hA : Asm) (h1 : UwTop) (h2 : SliceTop) (h3 : PbSmooth) (h3' : PbRight) (h4 : PbSupp) (h5 : PbEquiv)
    (h6 : MkTop) (h7 : MkCpt) (h8 : TopPt) (h9 : ZxDet) (h10 : HeadFam) (h11 : RadSliceTop) (h12 : RadOfFun)
    (h13 : RadExt) (h14 : ResTop) (hFP : PBI.FrameParam) (hRW : PBI.RadWordSlice) (hPS : PBI.PicSlice) :
    PBI.ExhPic :=
  hA h1 h2 h3 h3' h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hFP hRW hPS
end Formalism.FourierDecayAlt.P.CutEX
