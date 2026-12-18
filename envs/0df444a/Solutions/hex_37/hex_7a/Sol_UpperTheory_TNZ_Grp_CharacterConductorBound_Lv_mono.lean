-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.CharacterConductorBound.Lv_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:44:20.454258+00:00
-- url     : https://prove2.me/submissions/e177d6b2-70a5-4e08-a30d-ad7ac58505d1

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_9f.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductorBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.CharacterConductorBound
namespace UpperTheory.TNZ.Grp.CharacterConductorBound
theorem _root_.solution (ψ : 𝒪[k]ˣ →* ℂˣ) {c c' : ℕ} (h : c ≤ c') (hc : c ∈ Lv ψ) : c' ∈ Lv ψ :=
  fun u hu => hc u (Ideal.pow_le_pow_right h hu)
end UpperTheory.TNZ.Grp.CharacterConductorBound
