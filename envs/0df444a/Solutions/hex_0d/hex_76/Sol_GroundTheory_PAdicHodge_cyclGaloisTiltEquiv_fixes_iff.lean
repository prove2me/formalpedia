-- Prove2me | solution 1 for GroundTheory.PAdicHodge.cyclGaloisTiltEquiv_fixes_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:09:57.759257+00:00
-- url     : https://prove2.me/submissions/3e2d05ed-53cd-4957-9510-c591a68f598f

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_PAdicHodge_FWCyclotomicNorm
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
import Definitions.hex_06.hex_76.Def_GroundTheory_PAdicHodge_PerfectoidCriterion
import Definitions.hex_73.hex_e6.Def_GroundTheory_PAdicHodge_FWCyclotomic
import Theorems.hex_06.hex_eb.Thm_GroundTheory_PAdicHodge_galoisTiltEquiv_fixes_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "K∞" => cyclComplete p
local notation "K∞♭" => Tilt (cyclComplete p) NormedField.valuation (normInteger (cyclComplete p))
  normInteger_integers p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (L : IntermediateField K∞ ℂ_[p]) [FiniteDimensional K∞ L]
    (σ : algebraicClosure K∞ ℂ_[p] ≃ₐ[K∞] algebraicClosure K∞ ℂ_[p]) :
    (∀ y : algebraicClosure K∞♭ (Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p])
        normInteger_integers p),
        (y : Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p) ∈
          tiltIntermediateField p L → cyclGaloisTiltEquiv p σ y = y) ↔
      (∀ x : algebraicClosure K∞ ℂ_[p], (x : ℂ_[p]) ∈ L → σ x = x) :=
  galoisTiltEquiv_fixes_iff L σ
end GroundTheory.PAdicHodge
