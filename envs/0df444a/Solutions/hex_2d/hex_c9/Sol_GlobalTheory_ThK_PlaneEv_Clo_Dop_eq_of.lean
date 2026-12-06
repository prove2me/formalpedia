-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneEv.Clo.Dop_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:49.303985+00:00
-- url     : https://prove2.me/submissions/30b89be3-bfa5-47f6-baee-4a5229fcb996

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_3c.hex_d8.Thm_GlobalTheory_ThK_PlaneEv_Clo_coe_Dop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThK.PlaneEv.Clo
theorem _root_.solution (hD : HasDH F κ) (a b : κ → mixedEmbedding.mixedSpace F) (f f₁ : SInf F κ)
    (h : ⇑f₁ = dH a b ⇑f) : f₁ = Dop hD a b f :=
  DFunLike.coe_injective (by rw [h, coe_Dop])
end GlobalTheory.ThK.PlaneEv.Clo
