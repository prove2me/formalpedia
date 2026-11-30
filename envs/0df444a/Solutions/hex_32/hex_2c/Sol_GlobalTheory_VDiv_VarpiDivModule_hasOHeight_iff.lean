-- Prove2me | solution 1 for GlobalTheory.VDiv.VarpiDivModule.hasOHeight_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:16.57612+00:00
-- url     : https://prove2.me/submissions/c5d013fa-0deb-4ae9-9fb6-be9aa8ed8aa6

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}
namespace GlobalTheory.VDiv.VarpiDivModule
theorem _root_.solution [Algebra ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (H : VarpiDivModule p O S) (n : ℕ) :
    H.HasOHeight n ↔ H.G.height = n * Module.finrank ℤ_[p] O :=
  ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩
end GlobalTheory.VDiv.VarpiDivModule
