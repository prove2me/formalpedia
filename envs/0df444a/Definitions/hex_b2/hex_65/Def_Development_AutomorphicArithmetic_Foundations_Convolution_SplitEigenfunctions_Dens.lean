-- Prove2me | Definitions.hex_b2.hex_65.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Dens
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Dens
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:33:36.24732+00:00
-- url     : https://prove2.me/theorems/b265e19f-7cf9-547b-b546-b8c5b050b2fd
-- title:
--   Dens
-- statement:
--   Definitions and structural lemmas for Dens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/Dens.lean

import Definitions.hex_6d.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_DetCentralSection
import Definitions.hex_cf.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ExistsForm0
import Definitions.hex_72.hex_05.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_Imports
import Definitions.hex_61.hex_e8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_FormBd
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
open UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp


