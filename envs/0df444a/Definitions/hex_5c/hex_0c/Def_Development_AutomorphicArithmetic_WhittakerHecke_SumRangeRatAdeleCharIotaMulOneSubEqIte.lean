-- Prove2me | Definitions.hex_5c.hex_0c.Def_Development_AutomorphicArithmetic_WhittakerHecke_SumRangeRatAdeleCharIotaMulOneSubEqIte
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_SumRangeRatAdeleCharIotaMulOneSubEqIte
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:58:28.101078+00:00
-- url     : https://prove2.me/theorems/5c0c1620-aae0-56ba-b7a8-9fd4aed7bd13
-- title:
--   Sum Range Rat Adele Char Iota Mul One Sub Eq Ite
-- statement:
--   Definitions and structural lemmas for Sum Range Rat Adele Char Iota Mul One Sub Eq Ite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SumRangeRatAdeleCharIotaMulOneSubEqIte.lean

import Definitions.hex_ef.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Xg
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
noncomputable def eA : A ℚ := (0, 1)


