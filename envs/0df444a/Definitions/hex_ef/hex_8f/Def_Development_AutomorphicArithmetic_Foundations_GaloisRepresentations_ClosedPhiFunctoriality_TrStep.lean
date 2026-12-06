-- Prove2me | Definitions.hex_ef.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_TrStep
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_TrStep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:50:57.50437+00:00
-- url     : https://prove2.me/theorems/ef8f9ce2-8ef5-5624-a8f9-a4afd61c454b
-- title:
--   Tr Step
-- statement:
--   Definitions and structural lemmas for Tr Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/TrStep.lean

import Mathlib
import Definitions.hex_8b.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IntBasisAlt
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOne
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong GlobalTheory.WeilDeligne Matrix
open scoped Formalism.Per NNReal
open UpperTheory.Gal.ClosedPhiFromClosedTrace
namespace UpperTheory.Gal.ClosedPhiFromClosedTrace
variable {l : ℕ} [Fact l.Prime]
end UpperTheory.Gal.ClosedPhiFromClosedTrace


