-- Prove2me | Definitions.hex_66.hex_26.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigAtCmDatumOperatorOfEigAt
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_EigAtCmDatumOperatorOfEigAt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:07:35.622357+00:00
-- url     : https://prove2.me/theorems/6626a792-1a5e-59e0-a5ec-3f5aa15a88d2
-- title:
--   Eig At Cm Datum Operator Of Eig At
-- statement:
--   Definitions and structural lemmas for Eig At Cm Datum Operator Of Eig At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EigAtCmDatumOperatorOfEigAt.lean

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_5d.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_ContMkE
import Theorems.hex_70.hex_52.Thm_P2M_UpperTheory_ConvolutionTheory_R2_Pp_cont___6e0d9ac36422
import Theorems.hex_98.hex_68.Thm_UpperTheory_ConvolutionTheory_R2_Pp_cont_n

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
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder


