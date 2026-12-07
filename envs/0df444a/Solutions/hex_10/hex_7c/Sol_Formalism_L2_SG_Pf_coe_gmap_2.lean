-- Prove2me | solution 2 for Formalism.L2.SG.Pf.coe_gmap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:07.769815+00:00
-- url     : https://prove2.me/submissions/cc169465-e432-4a9f-8159-1e0907ef43ef

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V)
theorem solution (M : Submodule (𝓞 E) S.V) : (Formalism.HermitianLatticesTheory.gmap β M : Set S.V) = β '' M := by 
  rfl
