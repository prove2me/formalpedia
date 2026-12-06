-- Prove2me | Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:37:12.214359+00:00
-- url     : https://prove2.me/theorems/f530fa04-20f0-5895-972e-0e17b664febf
-- title:
--   Config AHaar Unfolding Measure
-- statement:
--   Definitions and structural lemmas for Config AHaar Unfolding Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
noncomputable section
namespace GlobalTheory.IterBochner
end GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
end GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
end GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (σ) in

def leviMat {n₁ : ℕ} {J₁ : Matrix (Fin n₁) (Fin n₁) E} (H : Plane E (n₁ + 2) n₁) (s t : Fin (n₁ + 2) → E)
    (u : Fin (n₁ + 2) → Fin n₁ → E) (l : (AE F E)ˣ) (g : UA σ J₁) : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) (AE F E) :=
  Matrix.of fun i j => (inclR (F := F) (AF F) (s j) • ((l : AE F E) • incV F H.x) + (incM F H.ι * mat g) *ᵥ incV F (u j) +
    inclR (F := F) (AF F) (t j) • (cA σ ((l⁻¹ : (AE F E)ˣ) : AE F E) • incV F H.y)) i
end GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
end GlobalTheory.IterBochner


