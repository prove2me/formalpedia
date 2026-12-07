-- Prove2me | Definitions.hex_e4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizers
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:04.021991+00:00
-- url     : https://prove2.me/theorems/e41e12e0-7774-5a85-ab22-a4d5c2da4221
-- title:
--   Doubling Embedding Stabilizers
-- statement:
--   Definitions and structural lemmas for Doubling Embedding Stabilizers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEmbeddingStabilizers.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_79.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfIsSkew
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_2a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightConvReal
import Definitions.hex_39.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocalStatement
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductIntegerStatement
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBoundStatement
import Definitions.hex_9a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizersStatement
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
open GlobalTheory.Doubling
noncomputable section
namespace GlobalTheory.DblHeightInt
open scoped ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def Conv {A : Type} [CommRing A] [TopologicalSpace A] {n : ℕ} (H : Subgroup (GL (Fin n) A))
    (G : Subgroup (GL (Fin (n + n)) A)) (ν : Aˣ →* ℝ≥0) (S : Set (GL (Fin (n + n)) A)) : Prop :=
  ∀ i : H × H →* G, (∀ h h', (i (h, h')).1.1 = blkMat finSumFinEquiv h.1.1 h'.1.1) →
    ∀ K : Subgroup G, (∀ g, g ∈ K ↔ g.1 ∈ S) → IwasawaOf finSumFinEquiv G.subtype ν K →
    ∀ μ : @Measure H (borel H), @Measure.IsHaarMeasure H _ _ (borel H) μ → ∃ R : ℝ, ∀ t : ℝ, R < t →
      @Integrable _ _ _ _ (borel H) (fun g => ((hgtOf finSumFinEquiv G.subtype ν K (i (1, g)) : ℝ≥0) : ℝ) ^ t) μ
end GlobalTheory.DblHeightInt
end


