-- Prove2me | Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_TwistedTraces_TraceEigenspaceOfSelfAdjointInvariantSubspaces
-- name    : Development_AutomorphicArithmetic_TwistedTraces_TraceEigenspaceOfSelfAdjointInvariantSubspaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:11:57.278946+00:00
-- url     : https://prove2.me/theorems/1d5fdbe9-c9a4-5418-b654-4b7d952e596f
-- title:
--   Trace Eigenspace Of Self Adjoint Invariant Subspaces
-- statement:
--   Definitions and structural lemmas for Trace Eigenspace Of Self Adjoint Invariant Subspaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceEigenspaceOfSelfAdjointInvariantSubspaces.lean

import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace
namespace UpperTheory.RedH
section Hil
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Hil
end UpperTheory.RedH


