-- Prove2me | Definitions.hex_20.hex_38.Def_Development_AutomorphicArithmetic_WhittakerHecke_ContinuousGL2BaseChangeDiagUnitInfiniteIdele
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ContinuousGL2BaseChangeDiagUnitInfiniteIdele
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:54:05.895002+00:00
-- url     : https://prove2.me/theorems/20386b6c-cfdd-54f3-ae15-e48d3a2c7818
-- title:
--   Continuous GL2 Base Change Diag Unit Infinite Idele
-- statement:
--   Definitions and structural lemmas for Continuous GL2 Base Change Diag Unit Infinite Idele, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ContinuousGL2BaseChangeDiagUnitInfiniteIdele.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)


