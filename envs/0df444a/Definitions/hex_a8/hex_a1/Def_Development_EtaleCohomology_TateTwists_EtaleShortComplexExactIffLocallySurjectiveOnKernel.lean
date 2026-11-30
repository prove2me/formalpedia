-- Prove2me | Definitions.hex_a8.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKernel
-- name    : Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKernel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:44.032933+00:00
-- url     : https://prove2.me/theorems/a8a1b77b-b5aa-5750-b08e-b94ff32773c0
-- title:
--   Etale Short Complex Exact Iff Locally Surjective On Kernel
-- statement:
--   Definitions and structural lemmas for Etale Short Complex Exact Iff Locally Surjective On Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleShortComplexExactIffLocallySurjectiveOnKernel.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_10.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
namespace LateralTheory.EtaleFoundations
abbrev secF (R : Type) [CommRing R] (U : Scheme.{0}) : Shv R ⥤ Type 1 :=
  sheafToPresheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R)) ⋙ (evaluation _ _).obj (op U) ⋙ forget _
end LateralTheory.EtaleFoundations


