-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.sf_good_grp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:16:40.837158+00:00
-- url     : https://prove2.me/submissions/ebd95934-211e-4845-9843-fd489036fdfc

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_of
import Theorems.hex_78.hex_fd.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_slice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) {T : (Mx k r → E) → Mx k r → E} (hP : Qx3.Pres L (UU Dc) T)
    (hLL : ∀ c ∈ OmX r, Qx2.LL k r L (Dc c) T) : (sfData E L ho).Good (grp T) :=
  sf_good_of ho (fun Φ h => hP Φ h)
    (fun Φ Ψ _ _ he c hc g hg hgD => (hLL c hc).loc (Φ c) (Ψ c) (fun x hx => he c hc x hx.1 hx.2) g ⟨hg, hgD⟩)
    (fun Φ Ψ h h' s c hc g hg hgD =>
      (hLL c hc).lin (Φ c) (Ψ c) s (Qx3.sf_slice h hc) (Qx3.sf_slice h' hc) g ⟨hg, hgD⟩)
end Formalism.FourierDecayAlt.P.Qx6
