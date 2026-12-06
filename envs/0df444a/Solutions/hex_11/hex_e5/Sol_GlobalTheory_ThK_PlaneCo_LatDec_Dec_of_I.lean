-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneCo.LatDec.Dec.of_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:20.669493+00:00
-- url     : https://prove2.me/submissions/6ae5a315-264c-484e-99e9-91e5c59af808

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransform
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.LatDec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n d n₁ d₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (H : Plane E n n₁) (H' : Plane E d d₁)
variable {σ X W H H'} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {v : Pl F}
namespace GlobalTheory.ThK.PlaneCo.LatDec
namespace Dec
theorem _root_.solution {γ : Matrix (Fin n) (Fin d) (AE F E)} (hγ : γ ∈ latAtV X W v)
    (h : (planeT σ X W H H' γ).1.1 = 0 ∧ (planeT σ X W H H' γ).2 = 0) : Dec σ X W H H' X₁ W₁ v γ := by
  refine ⟨⟨γ, hγ, Prod.ext (Prod.ext h.1 rfl) h.2⟩, ⟨0, zero_mem _, ?_⟩, ?_⟩
  · rw [map_zero, h.1]; rfl
  · rw [h.2]; exact zero_mem _
end Dec
end GlobalTheory.ThK.PlaneCo.LatDec
