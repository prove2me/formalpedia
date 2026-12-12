-- Prove2me | Definitions.hex_47.hex_6e.Def_MOAIProbabilityMatroidProphetResidualGap
-- name    : MOAIProbabilityMatroidProphetResidualGap
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T18:41:10.699566+00:00
-- url     : https://prove2.me/theorems/476e57fb-5d49-5aca-a0e0-7244b290fafd
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Residual.Gap
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Residual.Gap` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Residual/Gap.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_ae.hex_93.Def_MOAIProbabilityMatroidProphetResidualDeterministic

namespace OAI

namespace MatroidProphet
open Set Finset Pivots
variable {α : Type*} [Fintype α] [LinearOrder α]

lemma safeLayerStatistic_le_ncard
    {α : Type u_1} [Fintype α] [LinearOrder α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U I : Set α) (ε : Fin 2) :
    safeLayerStatistic M hE κ D C T h U I ε ≤ U.ncard := by
  let L := safeLayerSet M hE κ D C T h U I ε
  have hd : Pairwise (fun b c => Disjoint (L b) (L c)) := by
    intro b c hbc
    exact (nominalLayerSet_disjoint M hE κ D C h U ε hbc).mono
      (fun _ he => he.1.2) (fun _ he => he.1.2)
  have heq : (⋃ b, L b).ncard = ∑ b, (L b).ncard := by
    simpa only [finsum_eq_sum_of_fintype] using
      Set.ncard_iUnion_of_finite (fun b => Set.toFinite (L b)) hd
  rw [show safeLayerStatistic M hE κ D C T h U I ε = ∑ b, (L b).ncard from rfl, ← heq]
  apply Set.ncard_le_ncard _ (Set.toFinite U)
  intro e he
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he
  exact hb.1.2.1

noncomputable def nominalTransferGap (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U O I : Set α) (ε : Fin 2) : ℝ :=
  max ((safeLayerStatistic M hE κ D C T h U I ε : ℝ) -
    (κ : ℝ) * nominalRankStatistic M hE κ D C T h U O ε) 0

lemma safe_le_rank_add_gap
    {α : Type u_1} [Fintype α] [LinearOrder α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U O I : Set α) (ε : Fin 2) :
    (safeLayerStatistic M hE κ D C T h U I ε : ℝ) ≤
      (κ : ℝ) * nominalRankStatistic M hE κ D C T h U O ε +
        nominalTransferGap M hE κ D C T h U O I ε := by
  have hx := le_max_left ((safeLayerStatistic M hE κ D C T h U I ε : ℝ) -
    (κ : ℝ) * nominalRankStatistic M hE κ D C T h U O ε) 0
  unfold nominalTransferGap
  linarith

end MatroidProphet

end OAI


