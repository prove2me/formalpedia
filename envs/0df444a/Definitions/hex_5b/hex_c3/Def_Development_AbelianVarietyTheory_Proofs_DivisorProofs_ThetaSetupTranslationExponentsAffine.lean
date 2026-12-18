-- Prove2me | Definitions.hex_5b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTranslationExponentsAffine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupTranslationExponentsAffine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:15:20.495988+00:00
-- url     : https://prove2.me/theorems/5bc3c1fb-aaec-571b-9b94-2232ec7ac284
-- title:
--   Theta Setup Translation Exponents Affine
-- statement:
--   Definitions and structural lemmas for Theta Setup Translation Exponents Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSetupTranslationExponentsAffine.lean

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFConstMul
import Definitions.hex_b7.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransExpAffine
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


