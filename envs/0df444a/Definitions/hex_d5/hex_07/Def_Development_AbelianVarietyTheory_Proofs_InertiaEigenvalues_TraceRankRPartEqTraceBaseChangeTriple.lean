-- Prove2me | Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceRankRPartEqTraceBaseChangeTriple
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceRankRPartEqTraceBaseChangeTriple
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:48:44.980609+00:00
-- url     : https://prove2.me/theorems/d5074b59-6501-593b-986f-21af4c746b51
-- title:
--   Trace Rank RPart Eq Trace Base Change Triple
-- statement:
--   Definitions and structural lemmas for Trace Rank RPart Eq Trace Base Change Triple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceRankRPartEqTraceBaseChangeTriple.lean

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
namespace GlobalTheory.TripleTrace
open GlobalTheory.BlockComplement
end GlobalTheory.TripleTrace
end


