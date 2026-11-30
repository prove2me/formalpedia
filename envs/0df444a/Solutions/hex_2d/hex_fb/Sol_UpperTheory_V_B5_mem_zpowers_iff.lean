-- Prove2me | solution 1 for UpperTheory.V.B5.mem_zpowers_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:26:49.95896+00:00
-- url     : https://prove2.me/submissions/da219e97-c50d-497d-858a-147511989b4b

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}
namespace UpperTheory.V.B5
theorem _root_.solution {c : Γ} (h2 : c * c = 1) (g : Γ) : g ∈ Subgroup.zpowers c ↔ g = 1 ∨ g = c := by
  constructor
  · rintro ⟨n, rfl⟩
    have h : c ^ (2 : ℤ) = 1 := by rw [zpow_two, h2]
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left; simp only [zpow_mul, h, one_zpow]
    · right; simp only [zpow_add, zpow_mul, h, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _]
end UpperTheory.V.B5
