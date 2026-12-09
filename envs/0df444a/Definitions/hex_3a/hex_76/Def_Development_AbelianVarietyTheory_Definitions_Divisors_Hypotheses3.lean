-- Prove2me | Definitions.hex_3a.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses3
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses3
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:18:14.425954+00:00
-- url     : https://prove2.me/theorems/3a762f7d-6931-58ab-94a4-000851cd7a3e
-- title:
--   Hypotheses3
-- statement:
--   Definitions and structural lemmas for Hypotheses3, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/Hypotheses3.lean

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CovTop
structure Hypotheses3 : Prop where

  base : Hypotheses2

  g1 : GlobalTheory.Published.GrothendieckDeformation

  g4 : GlobalTheory.Published.ChowFormHyperplaneSection
end GlobalTheory.CovTop


