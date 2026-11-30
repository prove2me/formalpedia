-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.lam_eq_of_dist0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:33:40.697232+00:00
-- url     : https://prove2.me/submissions/b154c93d-a818-4c9f-8457-913d9cfefdc6

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (D : D7) {Ch Cg : ℝ} {T T' : ℕ} {b : ℝ} (X : BData D Ch Cg T T' b 0) (v : D.what₂.Tau) :
    (X.L v).lam = lamSH D.R (D.hc v) := by
  have h := X.hnear v
  unfold l1 at h
  funext a
  have h0 : |(X.L v).lam a - lamSH D.R (D.hc v) a| ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun a => |(X.L v).lam a - lamSH D.R (D.hc v) a|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ a)) h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
end Formalism.MainNotions.TheoremBConstants
