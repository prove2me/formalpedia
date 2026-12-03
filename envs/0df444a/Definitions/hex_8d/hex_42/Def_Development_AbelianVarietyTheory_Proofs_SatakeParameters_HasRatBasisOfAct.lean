-- Prove2me | Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:09:12.58535+00:00
-- url     : https://prove2.me/theorems/8d42676b-341d-531f-9fbc-901d25719fe7
-- title:
--   Has Rat Basis Of Act
-- statement:
--   Definitions and structural lemmas for Has Rat Basis Of Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasRatBasisOfAct.lean

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
noncomputable section
namespace GlobalTheory.FormsDescent
section General
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
def coordMap (F : Subfield K) (b : Module.Basis ι K V) (φ : K →ₗ[F] K) (v : V) : V :=
  ∑ i, φ (b.repr v i) • b i
end General
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
end GlobalTheory.FormsDescent
namespace GlobalTheory
end GlobalTheory


