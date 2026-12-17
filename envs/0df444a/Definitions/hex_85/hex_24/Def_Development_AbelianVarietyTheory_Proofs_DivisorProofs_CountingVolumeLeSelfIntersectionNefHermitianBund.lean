-- Prove2me | Definitions.hex_85.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountingVolumeLeSelfIntersectionNefHermitianBund
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountingVolumeLeSelfIntersectionNefHermitianBund
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:00:54.741488+00:00
-- url     : https://prove2.me/theorems/85248525-e4c8-5863-b579-dbd8005e0a14
-- title:
--   Counting Volume Le Self Intersection Nef Hermitian Bund
-- statement:
--   Definitions and structural lemmas for Counting Volume Le Self Intersection Nef Hermitian Bund, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountingVolumeLeSelfIntersectionNefHermitianBund.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
namespace GlobalTheory
open Filter Topology
end GlobalTheory


