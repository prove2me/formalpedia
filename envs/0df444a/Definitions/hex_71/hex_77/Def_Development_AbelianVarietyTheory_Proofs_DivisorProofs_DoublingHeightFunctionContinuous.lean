-- Prove2me | Definitions.hex_71.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionContinuous
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:17.16602+00:00
-- url     : https://prove2.me/theorems/7177a678-ea56-5aa1-bda7-35248cc7ed99
-- title:
--   Doubling Height Function Continuous
-- statement:
--   Definitions and structural lemmas for Doubling Height Function Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHeightFunctionContinuous.lean

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
namespace GlobalTheory.DblHeightHerm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def Conv {A : Type} [CommRing A] [TopologicalSpace A] {n : ℕ} (H : Subgroup (GL (Fin n) A))
    (G : Subgroup (GL (Fin (n + n)) A)) (ν : Aˣ →* ℝ≥0) (S : Set (GL (Fin (n + n)) A)) : Prop :=
  ∀ i : H × H →* G, (∀ h h', (i (h, h')).1.1 = blkMat finSumFinEquiv h.1.1 h'.1.1) →
    ∀ K : Subgroup G, (∀ g, g ∈ K ↔ g.1 ∈ S) → IwasawaOf finSumFinEquiv G.subtype ν K →
    Continuous (fun g : H => hgtOf finSumFinEquiv G.subtype ν K (i (g, 1))) ∧
    ∃ R : ℝ, ∀ μ : @Measure H (borel H), @Measure.IsHaarMeasure H _ _ (borel H) μ → ∀ t : ℝ, R < t →
      @Integrable _ _ _ _ (borel H) (fun g => ((hgtOf finSumFinEquiv G.subtype ν K (i (g, 1)) : ℝ≥0) : ℝ) ^ t) μ
end GlobalTheory.DblHeightHerm
end


