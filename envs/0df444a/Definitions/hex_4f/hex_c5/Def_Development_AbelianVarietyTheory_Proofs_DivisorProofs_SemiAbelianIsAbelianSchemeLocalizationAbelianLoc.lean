-- Prove2me | Definitions.hex_4f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianIsAbelianSchemeLocalizationAbelianLoc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianIsAbelianSchemeLocalizationAbelianLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:43:09.10554+00:00
-- url     : https://prove2.me/theorems/4fc52e21-bf27-596d-8d00-0b01d37cd2c4
-- title:
--   Semi Abelian Is Abelian Scheme Localization Abelian Loc
-- statement:
--   Definitions and structural lemmas for Semi Abelian Is Abelian Scheme Localization Abelian Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianIsAbelianSchemeLocalizationAbelianLoc.lean

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_93.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRestrictOfSubsetAbLocus
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbLocusAtPrime
end GlobalTheory.AbLocusAtPrime


