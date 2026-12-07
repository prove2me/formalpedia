-- Prove2me | Definitions.hex_87.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTorsionApproximation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTorsionApproximation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:35.524126+00:00
-- url     : https://prove2.me/theorems/873a5c78-2913-5b18-9f33-2e38ba5c1429
-- title:
--   Lubin Tate Torsion Approximation
-- statement:
--   Definitions and structural lemmas for Lubin Tate Torsion Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateTorsionApproximation.lean

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
namespace GlobalTheory.CompanionTheory.LTPer
section ThQ
variable {C : Type} [NormedField C] [IsUltrametricDist C]
end ThQ
end GlobalTheory.CompanionTheory.LTPer


