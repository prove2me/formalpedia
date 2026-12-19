-- Prove2me | Definitions.hex_c0.hex_63.Def_Development_AutomorphicArithmetic_WhittakerHecke_BaseChangeGL2CongruenceOfLevel
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_BaseChangeGL2CongruenceOfLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:00:38.037625+00:00
-- url     : https://prove2.me/theorems/c06341f5-375f-5171-a933-10709de38274
-- title:
--   Base Change GL2 Congruence Of Level
-- statement:
--   Definitions and structural lemmas for Base Change GL2 Congruence Of Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/BaseChangeGL2CongruenceOfLevel.lean

import Definitions.hex_ef.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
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
open scoped ValuativeRel


