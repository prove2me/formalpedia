-- Prove2me | Definitions.hex_41.hex_09.Def_MOAIProbabilityMatroidProphetResidualStatistics
-- name    : MOAIProbabilityMatroidProphetResidualStatistics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:46:03.424534+00:00
-- url     : https://prove2.me/theorems/4109d809-c3d7-5a28-904f-b6d5b9fa119d
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Residual.Statistics
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Residual.Statistics` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Residual/Statistics.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_9c.hex_80.Def_MOAIProbabilityMatroidProphetResidualNominal
import Definitions.hex_10.hex_eb.Def_MOAIProbabilityMatroidProphetResidualTransfer
import Definitions.hex_03.hex_86.Def_MOAIProbabilityMatroidProphetReversePaths

namespace OAI

namespace MatroidProphet
open Set Finset Pivots
variable {α : Type*} [Fintype α]

noncomputable def nominalLayerSet (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (U : Set α) (ε : Fin 2)
    (b : ParityWindow (activation h) ε) : Set α :=
  {e | e ∈ U ∧ activation h + 2 ≤ b.val.val ∧ b.val.val ≤ 0 ∧
    e ∈ nominalPath M hE κ D C h b.val.val ∧ e ∉ nominalPath M hE κ D C h (b.val.val - 1)}

noncomputable def nominalRankStatistic (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U O : Set α) (ε : Fin 2) : ℕ :=
  ∑ b : ParityWindow (activation h) ε,
    conditionalRank M (nominalLayerSet M hE κ D C h U ε b \ O)
      (nominalPath M hE κ D C h (b.val.val - 2) ∪ lowerCompetition M hE κ D C T b.val.val h)

noncomputable def safeLayerSet (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U I : Set α) (ε : Fin 2)
    (b : ParityWindow (activation h) ε) : Set α :=
  (I ∩ nominalLayerSet M hE κ D C h U ε b) \
    densityExpansion M hE κ (D h)
      (guardedPath M hE κ D C h (b.val.val - 2) ∪ lowerCompetition M hE κ D C T b.val.val h)

noncomputable def safeLayerStatistic (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U I : Set α) (ε : Fin 2) : ℕ :=
  ∑ b : ParityWindow (activation h) ε, (safeLayerSet M hE κ D C T h U I ε b).ncard

def boolParity (parity : Bool) : Fin 2 := if parity then 1 else 0

lemma boolParity_val (parity : Bool) : ((boolParity parity).val : ℤ) = (if parity then 1 else 0) := by
  cases parity <;> rfl

lemma nominalLayerSet_subset (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (U : Set α) (ε : Fin 2)
    (b : ParityWindow (activation h) ε) : nominalLayerSet M hE κ D C h U ε b ⊆ U :=
  fun _ he => he.1

lemma nominalLayerSet_disjoint (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (U : Set α) (ε : Fin 2) :
    Pairwise (fun b c => Disjoint (nominalLayerSet M hE κ D C h U ε b)
      (nominalLayerSet M hE κ D C h U ε c)) := by
  intro b c hbc
  apply Set.disjoint_left.mpr
  intro e hb hc
  have hval : b.val.val ≠ c.val.val := by
    intro heq
    exact hbc (Subtype.ext (Subtype.ext heq))
  rcases lt_or_gt_of_ne hval with hlt | hlt
  · exact hc.2.2.2.2 (nominalPath_mono M hE κ D C h (by omega) hb.2.2.2.1)
  · exact hb.2.2.2.2 (nominalPath_mono M hE κ D C h (by omega) hc.2.2.2.1)

end MatroidProphet

end OAI


