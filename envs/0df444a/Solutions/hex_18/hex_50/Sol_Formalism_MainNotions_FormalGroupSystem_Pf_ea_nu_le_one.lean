-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_nu_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:24:37.917158+00:00
-- url     : https://prove2.me/submissions/217ac2ee-6a27-4118-82cd-bc793d6cc488

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Theorems.hex_7d.hex_ac.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_nu_le_two
import Theorems.hex_7a.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_nu_two_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ : J ≤ m) (s : Fin n') {i : ℕ}
    (h1 : 1 ≤ i) (h3 : i ≤ NN k1 t J) : nu t lam0 w J s i ≤ nu t lam0 w J s 1 := by
  rcases Nat.lt_or_ge i 2 with hi | hi
  · have e : i = 1 := by omega
    subst e
    exact le_refl _
  · exact (ea_nu_le_two h hJ s hi h3).trans (ea_nu_two_le_one h J s)
end Formalism.MainNotions.FormalGroupSystem.Pf
