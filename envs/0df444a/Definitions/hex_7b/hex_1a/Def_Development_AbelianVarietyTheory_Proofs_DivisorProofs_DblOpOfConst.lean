-- Prove2me | Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblOpOfConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblOpOfConst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:01:25.197388+00:00
-- url     : https://prove2.me/theorems/7b1a36c9-8dbb-5b29-bc46-800ceb31a485
-- title:
--   Dbl Op Of Const
-- statement:
--   Definitions and structural lemmas for Dbl Op Of Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DblOpOfConst.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.DoublingLifts
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
def liftW (om : Rep σ X W) (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J)) (Φ₂ : (Fin n × Fin d → AF F) → ℂ)
    (f : UA σ W.J → ℂ) (g : UA σ X.J) : ℂ :=
  ∫ h in 𝓕, f h * starRingEnd ℂ (theta om Φ₂ g h) ∂μ
def dblOp (M : Model σ X W) (om : Rep σ X W) (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J))
    (Φ₁ Φ₂ : (Fin n × Fin d → AF F) → ℂ) (f : UA σ W.J → ℂ) : UA σ W.J → ℂ :=
  fun h => ∫ g in M.dom, theta om Φ₁ g h * liftW om μ 𝓕 Φ₂ f g ∂M.μ
end GlobalTheory.ThK.DoublingLifts
end


