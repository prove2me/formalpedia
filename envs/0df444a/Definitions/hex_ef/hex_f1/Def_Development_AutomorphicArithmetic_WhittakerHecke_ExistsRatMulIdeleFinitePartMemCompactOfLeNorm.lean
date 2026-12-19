-- Prove2me | Definitions.hex_ef.hex_f1.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatMulIdeleFinitePartMemCompactOfLeNorm
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatMulIdeleFinitePartMemCompactOfLeNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:54:51.568649+00:00
-- url     : https://prove2.me/theorems/eff16ecc-cb6f-55a4-a45c-6032539a19dd
-- title:
--   Exists Rat Mul Idele Finite Part Mem Compact Of Le Norm
-- statement:
--   Definitions and structural lemmas for Exists Rat Mul Idele Finite Part Mem Compact Of Le Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsRatMulIdeleFinitePartMemCompactOfLeNorm.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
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


