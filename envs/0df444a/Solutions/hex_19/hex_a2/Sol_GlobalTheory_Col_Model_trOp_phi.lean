-- Prove2me | solution 1 for GlobalTheory.Col.Model.trOp_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:40:17.433179+00:00
-- url     : https://prove2.me/submissions/9a915ecf-a6e0-4c40-827e-18bcc64b7c6c

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
variable [IsAdicComplete (Ideal.span {(p : R)}) R]
namespace GlobalTheory.Col.Model
theorem _root_.solution (hu : (p : R) ∈ nonunits R) (g : PowerSeries R) : trOp p (phi p hp.out.pos g) = p • g := by
  have := Algebra.trace_algebraMap_of_basis (basis p hu) g
  rw [Fintype.card_fin] at this
  exact this
end GlobalTheory.Col.Model
