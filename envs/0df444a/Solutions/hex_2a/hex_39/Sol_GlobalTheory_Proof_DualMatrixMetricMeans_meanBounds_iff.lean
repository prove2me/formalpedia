-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.meanBounds_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:50:48.978486+00:00
-- url     : https://prove2.me/submissions/ed29bc6e-fb37-41d7-9274-3f4848cf7d6d

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_8d.hex_63.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_testMap_iff
import Theorems.hex_27.hex_e1.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_infinitePlaceBound_iff
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_scalarLowerBound_iff
import Theorems.hex_5a.hex_a0.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_NumTie_sig
import Theorems.hex_9f.hex_1f.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_log_numB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.Proof.DualMatrixMetricMeans
theorem _root_.solution [IsTotallyComplex K] (hW : Df.WF) (S : IndefRows Df) (O : FunData K Df)
    (XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ)
    (vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K))
    (E : Type) [Field E] [NumberField E] [IsCMField E]
    (S0 : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (e : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → ℕ) (C x ε : ℝ)
    (hl : LinTie O XM vm) (hn : NumTie O E S0 e C (numB x ε)) :
    MeanBounds C hW S XM vm E S0 e O.k O.tt x ε ↔
      (1 ≤ x → (∀ v, IsUnit (O.X' v).det) ∧ LeafKer O →
        LeafIP S.toIndefData O C (numB x ε) ∧
          C * O.f * O.m * (O.N : ℝ) ^ 2 * numLa E x ε ≤ 3 * C * O.f * O.m * (O.N : ℝ) ^ 2 * numL x ε ∧
          ∀ v, -(C * O.f * O.m * (O.N : ℝ) ^ 2 * numLa E x ε) ≤ lamMin hW S v) := by
  unfold MeanBounds
  rw [← testMap_iff O hl, infinitePlaceBound_iff hW S O hl, log_numB, hn.sig, ← hn.1, ← hn.2.1]
  change (1 ≤ x → TestMap Df XM vm → MeanNormBound Df XM vm C O.f O.m O.N _ _ _ ∧
    ScalarLowerBound hW S C O.f O.m O.N _ _) ↔ _
  refine forall_congr' fun _ => forall_congr' fun hT => ?_
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨⟨fun _ => ha, hb.2.1.trans hb.1⟩, (scalarLowerBound_iff hW S _ _ _ _ _ _).1 hb⟩
  · rintro ⟨⟨ha, -⟩, hb⟩
    exact ⟨ha hT.2.ge, (scalarLowerBound_iff hW S _ _ _ _ _ _).2 hb⟩
end GlobalTheory.Proof.DualMatrixMetricMeans
