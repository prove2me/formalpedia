-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.shintani_weight_family_of_b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:58.190738+00:00
-- url     : https://prove2.me/submissions/bfa65e7d-5d7f-47d6-9c2a-78190b623171

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_PrimeDegreeVariant_baseChange_preserves_unitary_of
import Theorems.hex_21.hex_35.Thm_Formalism_MainNotions_StandardLattice_baseChange_preserves_unitary_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : UnusedSlot34.Conclusion₂)
    (hb2 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (σ : E →ₐ[F] E), GenusMassVolumes.IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E),
      GenusMassVolumes.IsHermND σ J → StandardLattice.SW1b2 F E σ M J) : StandardLattice.FamilyPartOne Fm := by
  intro x i
  exact StandardLattice.baseChange_preserves_unitary_of _ h hb2
end _root_.Formalism.MainNotions.StandardLattice
end Formalism.MainNotions.GlobalTheoryTheory
