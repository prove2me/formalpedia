-- Prove2me | Definitions.hex_fa.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:38:25.438395+00:00
-- url     : https://prove2.me/theorems/fa9232b8-e297-500c-a43b-9f8ca8f3223c
-- title:
--   Adapt Q
-- statement:
--   Definitions and structural lemmas for Adapt Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptQ.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.JacBridge
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
def adaptQ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
    (t : E →ₐ[F] Fv F v) {d d₁ : ℕ} (H' : Plane E d d₁) : Matrix (Fin d) (Fin d) (Fv F v) :=
  Matrix.of fun r i =>
    if i.1 = 0 then t (H'.x r) else if i.1 + 1 = d then t (H'.y r)
    else if h : i.1 - 1 < d₁ then t (H'.ι r ⟨i.1 - 1, h⟩) else 0
end GlobalTheory.JacBridge


