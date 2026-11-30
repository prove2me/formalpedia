-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.HomG.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:56:50.473721+00:00
-- url     : https://prove2.me/submissions/8ac0e2ce-8823-4d6a-9816-7b577cb39a5f

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {σ R : Type} [CommRing R]
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
namespace HomG
theorem _root_.solution {φ : (σ →₀ ℕ) →+ ℕ} {d : ℕ} {P Q : MvPolynomial σ R} (hP : HomG φ d P) (hQ : HomG φ d Q) :
    HomG φ d (P + Q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h
end HomG
end Formalism.MainNotions.ColumnSystems.Pf.Col
