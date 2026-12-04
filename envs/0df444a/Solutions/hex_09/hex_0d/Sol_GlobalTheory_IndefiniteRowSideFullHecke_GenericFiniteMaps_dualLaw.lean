-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.dualLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:18:10.141254+00:00
-- url     : https://prove2.me/submissions/4989f39b-43b2-4b47-8f01-95b2d63afb41

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_degCh2_eq
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_VB_IsVB_isIso_toBidual_of_local_frames


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
variable {k : Type} [Field k] {T : Scheme.{0}} [Algebra k Γ(T, ⊤)] {E F : T.Modules} {r : ℕ}
variable [IsIntegral T]
variable (k T)
namespace GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
theorem _root_.solution : DualLaw k T := fun E r h => by
  have := h.isIso_toBidual_of_local_frames
  rw [degCh2_eq h, degCh2_eq h.dual, ← chi_congr k (asIso (cartierDualToBidual E)), add_comm]
end GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
