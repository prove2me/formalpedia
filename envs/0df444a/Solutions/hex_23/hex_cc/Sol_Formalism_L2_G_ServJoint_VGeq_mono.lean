-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.VGeq.mono
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:50:45.724631+00:00
-- url     : https://prove2.me/submissions/30673398-1abd-45e2-af6c-da6af209a834

import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_dd.hex_1a.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_NormaliserValuationBound
import Definitions.hex_5a.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VAddEqVw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions (vAdd)
open Formalism.DivisionValues (vw)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.G.ServJoint
namespace VGeq
theorem _root_.solution {w : HeightOneSpectrum (𝓞 K)} {s s' : ℝ} {z : K} (h : VGeq w s z) (hs : s' ≤ s) : VGeq w s' z :=
  h.imp id (fun h' => hs.trans h')
end VGeq
end Formalism.L2.G.ServJoint
