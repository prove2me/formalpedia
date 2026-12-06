-- Prove2me | Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:36:12.395487+00:00
-- url     : https://prove2.me/theorems/c3e7ca28-d5a5-5481-a361-485f2ab465e6
-- title:
--   Unip Aug Le Jac Ker
-- statement:
--   Definitions and structural lemmas for Unip Aug Le Jac Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipAugLeJacKer.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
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
namespace GlobalTheory.JacquetLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
def unipAug (om : Rep σ X W) (H' : Plane E d d₁) (v : Pl F) : Submodule ℂ ((Fin n × Fin d → Fv F v) → ℂ) :=
  Submodule.span ℂ {z | ∃ u ∈ unip σ W H', u ∈ UAt σ W (evFin F v) ∧ ∃ φ₀ ∈ SB (Fin n × Fin d → Fv F v),
    ∃ φ₁ ∈ SB (Fin n × Fin d → Fv F v), Acts (evFin F v) (om (1, u)) φ₀ φ₁ ∧ z = φ₁ - φ₀}
def jacKer (om : Rep σ X W) (H' : Plane E d d₁) (v : Pl F) : Submodule ℂ ((Fin n × Fin d → Fv F v) → ℂ) :=
  augAt om v ⊔ unipAug om H' v
end GlobalTheory.JacquetLine


