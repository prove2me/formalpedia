-- Prove2me | Definitions.hex_47.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoExpMulPoly
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoExpMulPoly
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:48:30.641663+00:00
-- url     : https://prove2.me/theorems/470aaa73-9375-5239-849b-c11c435d4b8f
-- title:
--   Tendsto Exp Mul Poly
-- statement:
--   Definitions and structural lemmas for Tendsto Exp Mul Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoExpMulPoly.lean

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_59.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_ExpNegGlueHolds
import Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E.E3
namespace GlobalTheory.CompanionTheory.LocExponent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
end GlobalTheory.CompanionTheory.LocExponent
namespace GlobalTheory.CompanionTheory.LocExponent
end GlobalTheory.CompanionTheory.LocExponent
end


