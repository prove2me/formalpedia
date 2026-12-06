-- Prove2me | Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:47:37.829391+00:00
-- url     : https://prove2.me/theorems/e3de4e18-c6ce-525e-97ee-7a560e292a33
-- title:
--   Is Shear
-- statement:
--   Definitions and structural lemmas for Is Shear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsShear.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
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
noncomputable section
namespace GlobalTheory.ConeSmallMidJB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def IsSwap {d d₁ e : ℕ} {J : Matrix (Fin d) (Fin d) E} (H' : Plane E d d₁) (H₂ : Plane E d₁ e) (w : UA σ J) : Prop :=
  w ∈ ratU σ J ∧ mat w *ᵥ incV F H'.x = incV F (H'.ι *ᵥ H₂.x) ∧ mat w *ᵥ incV F H'.y = incV F (H'.ι *ᵥ H₂.y) ∧
    mat w *ᵥ incV F (H'.ι *ᵥ H₂.x) = incV F H'.x ∧ mat w *ᵥ incV F (H'.ι *ᵥ H₂.y) = incV F H'.y ∧
    mat w * incM F (H'.ι * H₂.ι) = incM F (H'.ι * H₂.ι)
def IsShear {d d₁ e : ℕ} {J : Matrix (Fin d) (Fin d) E} (H' : Plane E d d₁) (H₂ : Plane E d₁ e)
    (nn : AE F E → UA σ J) : Prop :=
  ∀ c, mat (nn c) *ᵥ incV F H'.x = incV F H'.x ∧
    mat (nn c) *ᵥ incV F (H'.ι *ᵥ H₂.x) = incV F (H'.ι *ᵥ H₂.x) + c • incV F H'.x ∧
    mat (nn c) *ᵥ incV F (H'.ι *ᵥ H₂.y) = incV F (H'.ι *ᵥ H₂.y) ∧
    mat (nn c) *ᵥ incV F H'.y = incV F H'.y - cA σ c • incV F (H'.ι *ᵥ H₂.y) ∧
    mat (nn c) * incM F (H'.ι * H₂.ι) = incM F (H'.ι * H₂.ι)
end GlobalTheory.ConeSmallMidJB
end


