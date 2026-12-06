-- Prove2me | Definitions.hex_08.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwoPlaneFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwoPlaneFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:10:22.011048+00:00
-- url     : https://prove2.me/theorems/08208e39-ff6f-58a3-838e-d62aa856cf67
-- title:
--   Is Two Plane Frame
-- statement:
--   Definitions and structural lemmas for Is Two Plane Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTwoPlaneFrame.lean

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCentreLawZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.PlaneTwo GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.DescB.PlaneTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) in

def IsTwoPlaneFrame {n n₁ n₂ : ℕ} (Y : Spc F E n) (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) (c : E) {r : ℕ} (h1 : 1 < r)
    (Xf Yf : Matrix (Fin n) (Fin r) E) : Prop :=
  IsWittFrame σ (c • Y.J.map σ) Xf Yf ∧ (fun k => Xf k ⟨0, by omega⟩) = H₁.x ∧ (fun k => Xf k ⟨1, h1⟩) = xTwo H₁ H₂ ∧
    (fun k => Yf k ⟨0, by omega⟩) = c⁻¹ • H₁.y ∧ (fun k => Yf k ⟨1, h1⟩) = c⁻¹ • yTwo H₁ H₂
end GlobalTheory.ThK.DescB.PlaneTwo
end


