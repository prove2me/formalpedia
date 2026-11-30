-- Prove2me | Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T22:00:43.633142+00:00
-- url     : https://prove2.me/theorems/49f92487-eb22-5d23-8830-d71eafcba709
-- title:
--   Integrable On Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Integrable On Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnFundamentalDomain.lean

import Definitions.hex_67.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_BlockMatrixIdentity_BlockMatOne
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl PositivityTheory.Affgl.CT Topology Matrix
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.ConstTerm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
end GlobalTheory.CompanionTheory.ConstTerm
end


