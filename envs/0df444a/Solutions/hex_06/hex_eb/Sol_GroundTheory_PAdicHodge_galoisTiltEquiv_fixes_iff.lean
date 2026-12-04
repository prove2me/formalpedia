-- Prove2me | solution 1 for GroundTheory.PAdicHodge.galoisTiltEquiv_fixes_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:22.606479+00:00
-- url     : https://prove2.me/submissions/969e13f3-f141-4109-9e12-240e6147010d

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
import Theorems.hex_60.hex_4c.Thm_GroundTheory_PAdicHodge_untiltGalEquiv_galoisTiltEquiv
import Theorems.hex_f8.hex_08.Thm_GroundTheory_PAdicHodge_untiltField_tiltIntermediateField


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
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C] [IsAlgClosed C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "Ω" => algebraicClosure K C
local notation "Ω♭" => algebraicClosure K♭ C♭
namespace GroundTheory.PAdicHodge
theorem _root_.solution (L : IntermediateField K C) [FiniteDimensional K L]
    (σ : Ω ≃ₐ[K] Ω) :
    (∀ y : Ω♭, (y : C♭) ∈ tiltIntermediateField p L → galoisTiltEquiv K C p σ y = y) ↔
      (∀ x : Ω, (x : C) ∈ L → σ x = x) := by
  obtain ⟨hfin, hL⟩ := untiltField_tiltIntermediateField (p := p) L
  have key := untiltGalEquiv_fixes_iff (galoisTiltEquiv K C p σ) (tiltIntermediateField p L)
  rw [untiltGalEquiv_galoisTiltEquiv, hL] at key
  exact key.symm
end GroundTheory.PAdicHodge
