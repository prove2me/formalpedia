-- Prove2me | Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T17:12:24.649561+00:00
-- url     : https://prove2.me/theorems/800d3cea-9dd7-5869-9e1e-9ce5433e2e66
-- title:
--   Injective Of Flat
-- statement:
--   Definitions and structural lemmas for Injective Of Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InjectiveOfFlat.lean

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_17.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoNearNormalPointOfFiniteBirational
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MorphismExtensionFromGenericPointStatement
import Definitions.hex_12.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMorphismEqOfLocalInjectiveStatement
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDominantGenericStalkOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.TorRef
namespace GlobalTheory.ExtAtProof
end GlobalTheory.ExtAtProof


