-- Prove2me | Definitions.hex_b6.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ATrPull
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ATrPull
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T05:05:32.317459+00:00
-- url     : https://prove2.me/theorems/b6c174b6-534f-5847-8e3d-0d5f6ecb155d
-- title:
--   ATr Pull
-- statement:
--   Definitions and structural lemmas for ATr Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/ATrPull.lean

import Mathlib
import Definitions.hex_6f.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_GalOfKer
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Theorems.hex_3e.hex_a8.Thm_GlobalTheory_UPel_HT_HeckeAd_mem_heckeSubA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
open GlobalTheory.UPel.HT.Hecke.PullHecke
open GlobalTheory.UPel.HT.HeckeAd (IsTranslA heckeSubA mem_heckeSubA)
attribute [local instance] Over.cartesianMonoidalCategory
namespace UpperTheory.Gal.FiniteEtaleModels
end UpperTheory.Gal.FiniteEtaleModels


