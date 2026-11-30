-- Prove2me | Definitions.hex_68.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommute
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommute
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:36.71585+00:00
-- url     : https://prove2.me/theorems/6816dc81-d3ff-48da-90a9-32c1f0d620ab
-- title:
--   Superconnection Wedge Anticommute
-- statement:
--   Definitions and structural lemmas for Superconnection Wedge Anticommute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionWedgeAnticommute.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_TorsionForm_Pullback_wedge_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm.WedgeBase
variable {m : ℕ}
def wedgeLin (k : Fin m) : Ext m →ₗ[ℂ] Ext m where
  toFun := wedge k
  map_add' := GlobalTheory.TorsionForm.Pullback.wedge_add k
  map_smul' := GlobalTheory.TorsionForm.Pullback.wedge_smul k
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
end GlobalTheory.TorsionForm.WedgeBase


