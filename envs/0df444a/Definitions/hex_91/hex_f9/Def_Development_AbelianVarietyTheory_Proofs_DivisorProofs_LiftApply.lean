-- Prove2me | Definitions.hex_91.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:11:10.920285+00:00
-- url     : https://prove2.me/theorems/91f9e199-7d11-5d1c-b44d-ab191e66d2bd
-- title:
--   Lift Apply
-- statement:
--   Definitions and structural lemmas for Lift Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftApply.lean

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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.ThKLiftConst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def lift {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (f : UA σ W.J → ℂ)
    (Φ₁ : (Fin n × Fin d → AF F) → ℂ) (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J)) (g : UA σ X.J) : ℂ :=
  ∫ h in 𝓕, f h * (starRingEnd ℂ) (theta om Φ₁ g h) ∂μ
end GlobalTheory.ThKLiftConst


