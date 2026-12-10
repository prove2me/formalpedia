-- Prove2me | Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T15:25:57.789886+00:00
-- url     : https://prove2.me/theorems/982604b0-ae78-5294-8595-cc927432315b
-- title:
--   Unique Up To Target Group
-- statement:
--   Definitions and structural lemmas for Unique Up To Target Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueUpToTargetGroup.lean

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
namespace GlobalTheory.ShareOn
open scoped Matrix
section Unitary
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def intOf (x : E) (hx : IsIntegral ℤ x) : 𝓞 E := ⟨x, hx⟩
end Unitary
end GlobalTheory.ShareOn
namespace GlobalTheory.ShareOn
open scoped Matrix
section Transfer
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
end Transfer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ShareOn


