-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ssg_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:20.509659+00:00
-- url     : https://prove2.me/submissions/145ac244-011f-4d47-bbc1-fdbb9a36175c

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_a8.hex_10.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricFamilySpan
import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Theorems.hex_11.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_symIntAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] {mu E : ℝ} {o : ℕ}
    (w : O) {σ : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)} (h : σ ∈ SSg O C0 Cde CE1 CE2 X mu E o) :
    InWj w σ 0 := by
  have : SSg O C0 Cde CE1 CE2 X mu E o ≤ wjSub w 0 := by
    refine Submodule.span_le.2 ?_
    rintro σ ⟨β, _, _, s, hs, rfl⟩
    exact (inA_iff_wj w).1 (symIntAt C0 CE1 CE2 X O mu β s fun j => Submodule.subset_span (hs j))
  exact this h
end Formalism.MainNotions.ColumnSystems.Pf
