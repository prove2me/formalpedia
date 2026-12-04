-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.polynomialRadial_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:02:13.982686+00:00
-- url     : https://prove2.me/submissions/6dbf9eab-9c8e-4b79-9b7f-35ed6e6137ad

import Definitions.hex_9f.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstS
import Definitions.hex_85.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSection
import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
theorem _root_.solution (h0 : PolynomialRadialAtSectionOfPhaseInvariance) : PolyRadialSOfCut :=
  fun hT hTr hD hK hF hA hC hP hE hW => hTr hT (h0 hD hK hF hA hC hP hE hW)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
