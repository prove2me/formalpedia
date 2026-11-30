-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.canonical_Psi_ne_zero_of_path_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:34:37.042313+00:00
-- url     : https://prove2.me/submissions/9854ce4d-5708-409d-90d6-abfa822ddaeb

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_48.hex_3c.Thm_Formalism_MainNotions_LemmaBAlt_canonical_tableau_standard
import Theorems.hex_62.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_Psi_fin_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h17 : PathBasisOverRing D) (R : Type) [CommRing R] [Nontrivial R] {N n : ℕ}
    {LL : Letters (Fin N)} {B : Fin N → ℕ} (P : PPath n N LL B) : Psi R P.mu (Ican P.mu) ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Psi_fin_zero]; exact one_ne_zero
  · have : NeZero n := ⟨hn.ne'⟩
    have hli := (h17 R N n LL B).1
    have := hli.ne_zero (⟨(P, Ican P.mu), canonical_tableau_standard (P.dom _)⟩ :
      {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2})
    exact this
end Formalism.MainNotions.LemmaBAlt
