-- Prove2me | Definitions.hex_db.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_NormUniq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_NormUniq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:59:20.420477+00:00
-- url     : https://prove2.me/theorems/dbef3307-5caf-5ba7-8b51-5d874b6b0efd
-- title:
--   Norm Uniq
-- statement:
--   Definitions and structural lemmas for Norm Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/NormUniq.lean

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
import Definitions.hex_bc.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_IsoEq
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp


