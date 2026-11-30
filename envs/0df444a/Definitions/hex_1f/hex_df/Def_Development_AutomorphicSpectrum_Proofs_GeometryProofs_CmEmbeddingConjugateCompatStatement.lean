-- Prove2me | Definitions.hex_1f.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmEmbeddingConjugateCompatStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmEmbeddingConjugateCompatStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:53:22.006321+00:00
-- url     : https://prove2.me/theorems/1fdf59ff-7c57-5218-ab56-58a3da44f566
-- title:
--   Cm Embedding Conjugate Compat Statement
-- statement:
--   Definitions and structural lemmas for Cm Embedding Conjugate Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmEmbeddingConjugateCompatStatement.lean

import Mathlib
import Definitions.hex_e6.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmEmbeddingConjugateCompat
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT


