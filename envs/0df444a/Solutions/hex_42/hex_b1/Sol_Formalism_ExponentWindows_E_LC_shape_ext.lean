-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.shape_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:15:24.791078+00:00
-- url     : https://prove2.me/submissions/428a9454-f7a2-40b9-8dc8-bd6eecb71e40

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution {O : Type} [CommRing O] [Nontrivial O] (B : Base O) (ell : ℕ) (hℓ : 2 ≤ B.ℓ)
    (hsh : B.PShape ell) :
    ∃ (E : ℕ → Polynomial O) (u : ℕ → PowerSeries O), (∀ s, (E s).Monic) ∧
      (∀ s, (E s).natDegree = B.ℓ ^ s) ∧ (∀ s, ∀ i < B.ℓ ^ s, (B.ℓ : O) ∣ (E s).coeff i) ∧
      (∀ s, Associated ((E s).coeff 0) (B.ℓ : O)) ∧ (∀ s, IsUnit (u s)) ∧
      ∀ s < ell, B.p s = u s * (E s : PowerSeries O) := by
  have hall : ∀ s, ∃ (E : Polynomial O) (u : PowerSeries O), E.Monic ∧ E.natDegree = B.ℓ ^ s ∧
      (∀ i < B.ℓ ^ s, (B.ℓ : O) ∣ E.coeff i) ∧ Associated (E.coeff 0) (B.ℓ : O) ∧ IsUnit u ∧
      (s < ell → B.p s = u * (E : PowerSeries O)) := by
    intro s
    by_cases hs : s < ell
    · obtain ⟨E, u, h1, h2, h3, h4, h5, h6⟩ := hsh s hs
      exact ⟨E, u, h1, h2, h3, h4, h5, fun _ => h6⟩
    · have hpos : B.ℓ ^ s ≠ 0 := pow_ne_zero _ (by omega)
      refine ⟨Polynomial.X ^ (B.ℓ ^ s) + Polynomial.C (B.ℓ : O), 1,
        Polynomial.monic_X_pow_add_C _ hpos, Polynomial.natDegree_X_pow_add_C, ?_, ?_, isUnit_one,
        fun h => absurd h hs⟩
      · intro i hi
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
          Polynomial.coeff_C]
        split_ifs
        · exact dvd_rfl
        · exact dvd_zero _
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (fun h => hpos h.symm), zero_add,
          Polynomial.coeff_C_zero]
  choose E u h1 h2 h3 h4 h5 h6 using hall
  exact ⟨E, u, h1, h2, h3, h4, h5, h6⟩
end Formalism.ExponentWindows.E.LC
