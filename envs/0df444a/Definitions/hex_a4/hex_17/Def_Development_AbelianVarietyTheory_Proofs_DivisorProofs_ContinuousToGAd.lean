-- Prove2me | Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:09:03.560761+00:00
-- url     : https://prove2.me/theorems/a4175d47-05d6-5bba-8036-960659cb6ffc
-- title:
--   Continuous To GAd
-- statement:
--   Definitions and structural lemmas for Continuous To GAd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousToGAd.lean

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK.GLTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def FrameOf {n n₁ n₂ r : ℕ} (c : E) (H : Plane E n n₁) (H₁ : Plane E n₁ n₂) (X Y : Matrix (Fin n) (Fin r) E)
    (h1 : 1 < r) : Prop :=
  (∀ k, X k ⟨0, by omega⟩ = H.x k) ∧ (∀ k, X k ⟨1, h1⟩ = (H.ι *ᵥ H₁.x) k) ∧
    (∀ k, Y k ⟨0, by omega⟩ = c⁻¹ * H.y k) ∧ ∀ k, Y k ⟨1, h1⟩ = c⁻¹ * (H.ι *ᵥ H₁.y) k
end GlobalTheory.ThK.GLTwo
end


