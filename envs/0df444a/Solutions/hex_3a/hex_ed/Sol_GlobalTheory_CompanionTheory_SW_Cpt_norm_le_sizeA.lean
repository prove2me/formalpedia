-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Cpt.norm_le_sizeA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:54:27.999394+00:00
-- url     : https://prove2.me/submissions/cf741de8-825f-49de-8d38-61a2fc4012db

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Cpt
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.Cpt
theorem _root_.solution {d n M : ℕ} (Z : Fin n → Fin M → Fin d → AF F) (a i k)
    (v : InfinitePlace F) : ‖fstA F (Z a i k) v‖ ≤ sizeA Z := by
  have h1 : ‖fstA F (Z a i k) v‖ ≤ ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖ :=
    Finset.single_le_sum (f := fun v : InfinitePlace F => ‖fstA F (Z a i k) v‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
  have h2 : ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖ ≤
      ∑ k, ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖ :=
    Finset.single_le_sum (f := fun k => ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have h3 : ∑ k, ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖ ≤
      ∑ i, ∑ k, ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖ :=
    Finset.single_le_sum (f := fun i => ∑ k, ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  have h4 : ∑ i, ∑ k, ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖ ≤ sizeA Z :=
    Finset.single_le_sum (f := fun a => ∑ i, ∑ k, ∑ v : InfinitePlace F, ‖fstA F (Z a i k) v‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  exact h1.trans (h2.trans (h3.trans h4))
end GlobalTheory.CompanionTheory.SW.Cpt
