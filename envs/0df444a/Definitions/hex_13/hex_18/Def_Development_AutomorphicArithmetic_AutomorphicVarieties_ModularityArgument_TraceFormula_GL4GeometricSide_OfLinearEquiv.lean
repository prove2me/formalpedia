-- Prove2me | Definitions.hex_13.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_OfLinearEquiv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_OfLinearEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:57.607239+00:00
-- url     : https://prove2.me/theorems/1318315e-6917-5423-ac30-0113a5375ba7
-- title:
--   Of Linear Equiv
-- statement:
--   Definitions and structural lemmas for Of Linear Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/OfLinearEquiv.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open scoped InnerProductSpace
namespace UpperTheory.V.Z.GSp4Splitting
section Gen
variable {G : Type} [TopologicalSpace G]
def WC {W : Type} [AddCommGroup W] [Module ℂ W] (f : G → W) : Prop :=
  ∀ φ : Module.Dual ℂ W, Continuous fun g => φ (f g)
end Gen
section Fin
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
end Fin
end UpperTheory.V.Z.GSp4Splitting


