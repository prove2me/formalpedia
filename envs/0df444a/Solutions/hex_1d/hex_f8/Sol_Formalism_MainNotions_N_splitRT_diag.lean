-- Prove2me | solution 1 for Formalism.MainNotions.N.splitRT_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:45:45.935566+00:00
-- url     : https://prove2.me/submissions/3a76ce54-af73-4fe7-b061-b764cb1ffebf

import Mathlib
import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N
open Matrix
private theorem sumSplitEquiv_apply_lemma (Kf : Type) [Field Kf] (r t : ℕ) (z : Fin (r + t) → Kf) :
    splitRT Kf r t z = (fun i => z (Fin.castAdd t i), fun j => z (Fin.natAdd r j)) := by
  first
  | rfl
  | (refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp [splitRT])
section Block
variable {Γ k : Type} [Group Γ] [Field k] {a b : ℕ}
end Block
end Formalism.MainNotions.N
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Matrix
namespace Formalism.MainNotions.N
theorem _root_.solution (Kf : Type) [Field Kf] (r t : ℕ) (c : Kf) (z : Fin (r + t) → Kf) :
    splitRT Kf r t ((Matrix.diagonal (fun k : Fin (r + t) => if (k : ℕ) < r then 1 else c)).mulVec z) =
      ((splitRT Kf r t z).1, c • (splitRT Kf r t z).2) := by
  simp only [sumSplitEquiv_apply_lemma]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal]
end Formalism.MainNotions.N
