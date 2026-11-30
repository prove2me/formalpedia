-- Prove2me | solution 1 for GlobalTheory.Cong.linApprox_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:56:58.850523+00:00
-- url     : https://prove2.me/submissions/920b7047-2333-4caf-be10-6553ec703c9e

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormAevalSubLe
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cong
variable {k : Type} [NormedField k]
namespace GlobalTheory.Cong
theorem _root_.solution {Γ : Type} [Group Γ] {a : ℕ} {r : Γ →* GL (Fin a) k} {C : Set (Γ →* GL (Fin a) k)} (h : r ∈ C) :
    LinApprox r C := fun ε hε =>
  ⟨{r}, fun _ => 1, by simpa using h, fun g => by simpa using hε.le⟩
end GlobalTheory.Cong
