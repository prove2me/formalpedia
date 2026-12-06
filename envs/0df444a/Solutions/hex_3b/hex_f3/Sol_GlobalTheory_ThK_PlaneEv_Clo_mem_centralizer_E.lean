-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneEv.Clo.mem_centralizer_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:31:09.887039+00:00
-- url     : https://prove2.me/submissions/614e7e8b-e014-42ef-abed-f6a0fe02e458

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {n d d₁ : ℕ} (hd : d = d₁ + 2)
variable (hD : HasDH F (Fin n × Fin d))
namespace GlobalTheory.ThK.PlaneEv.Clo
theorem _root_.solution (T : Module.End ℂ (SInf F (Fin n × Fin d)))
    (hT : ∀ a₁ b₁ : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F,
      T * Dop hD (ins0 hd a₁) (ins0 hd b₁) = Dop hD (ins0 hd a₁) (ins0 hd b₁) * T) :
    ∀ S ∈ Ealg hd hD, T * S = S * T := by
  intro S hS
  have : Ealg hd hD ≤ Subalgebra.centralizer ℂ {T} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a₁, b₁, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact hT a₁ b₁
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 (this hS) T rfl)
end GlobalTheory.ThK.PlaneEv.Clo
