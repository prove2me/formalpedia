-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.cofin_monic_on_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:46:42.463505+00:00
-- url     : https://prove2.me/submissions/dd5cceda-8d4a-45d4-887c-de2230e0219b

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMonicAevalMemOfLeSup
import Definitions.hex_23.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteCenterMonicAnnihilator
import Theorems.hex_b0.hex_66.Thm_GlobalTheory_CompanionTheory_Affgl_minpoly_on_killed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
namespace GlobalTheory.CompanionTheory.CTFin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ)
    (J : Set (Module.End ℂ (Sm E n))), Cofin J → ∀ z ∈ Zalg E n, ∃ p : Polynomial ℂ, p.Monic ∧
      ∀ φ : Sm E n, (∀ j ∈ J, j φ = 0) → Polynomial.aeval z p φ = 0 :=
  fun E _ _ _ n J hJ z hz => GlobalTheory.CompanionTheory.Affgl.minpoly_on_killed E n J hJ z hz
end GlobalTheory.CompanionTheory.CTFin
