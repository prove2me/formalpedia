-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3.fv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:06:34.42109+00:00
-- url     : https://prove2.me/submissions/afa6d183-fb46-4ed5-b4a5-c151cfe3d95b

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (b : Fin (r + 1)) : fvec k r z b ∈ Fsp k r z :=
  Submodule.subset_span ⟨b, rfl⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
