-- Prove2me | Definitions.hex_82.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_SumRefine
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_SumRefine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T17:27:12.448707+00:00
-- url     : https://prove2.me/theorems/8298dd66-0f28-5ccc-bf4f-0ee3b8d2c49e
-- title:
--   Sum Refine
-- statement:
--   Definitions and structural lemmas for Sum Refine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/SumRefine.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_80.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOperatorVectorEq
import Definitions.hex_6d.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Finset
open GlobalTheory.CuspRep
open PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.Desc
namespace UpperTheory.V.Z.GSp4Splitting
section Avg
variable {K M : Type*} [Group K] [AddCommGroup M] [Module ℂ M]
def av (ρ : K →* Module.End ℂ M) (S : Subgroup K) (m : M) : M :=
  ((S.index : ℂ)⁻¹) • ∑ᶠ q : K ⧸ S, ρ q.out m
end Avg
section Core
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
end Core
end UpperTheory.V.Z.GSp4Splitting


