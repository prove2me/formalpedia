-- Prove2me | Definitions.hex_7a.hex_2f.Def_COAICombinatoricsContingencyTablesSamplingPhysicalGraphDegree
-- name    : COAICombinatoricsContingencyTablesSamplingPhysicalGraphDegree
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:24:05.726589+00:00
-- url     : https://prove2.me/theorems/7a2fc9fa-3e1c-5b56-b343-31851376851e
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingPhysicalGraphDegree
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_ea.hex_b6.Def_COAICombinatoricsContingencyTablesSamplingPhysicalRepairGraph
import Definitions.hex_fb.hex_79.Def_COAICombinatoricsContingencyTablesTransportFiniteExchangeDegree
import Definitions.hex_a9.hex_e2.Def_COAICombinatoricsContingencyTablesTransportFiniteRepairDegree

namespace OAI

/-! # The manuscript's finite neighbor bound on the physical small graph -/

namespace ContingencyTables.SmallGraphProfiles

open scoped Classical
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles
open CompletionCounts SmallContextEnumeration RowMajorEnumeration IntegerWeightedTransport

universe u

variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

noncomputable def fullNeighbors (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (hB : ∀ i j,firstPaperSmall r c U i j=true → B i j=U)
    (v : SmallProfile (firstPaperSmall r c U)) :=
  ((fullEdges r c U L B hB).filter (fun p => p.1=v)).image Prod.snd

lemma fullNeighbors_subset (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (hB : ∀ i j,firstPaperSmall r c U i j=true → B i j=U)
    (v : SmallProfile (firstPaperSmall r c U)) :
    fullNeighbors r c U L B hB v ⊆ exchangeCandidates v ∪
      repairNeighbors
        (fun z : PositiveDefects (firstPaperSmall r c U) B r c L => naturalProfile z.val)
        (fun z => rawChoice (firstPaperSmall r c U) U
          (wordChoices (firstPaperSmall r c U) U (repairWord r c U L B hB z))) v := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp hp
  rcases Finset.mem_union.mp he with he|he
  · apply Finset.mem_union_left
    have ha := (Finset.mem_filter.mp he).2
    rw [hv] at ha
    exact adjacent_mem_candidates ha
  · apply Finset.mem_union_right
    rcases Finset.mem_union.mp he with he|he
    · obtain ⟨z,_,hz⟩ := Finset.mem_image.mp he
      subst p
      exact mem_repairNeighbors_forward _ _ v z hv
    · obtain ⟨z,_,hz⟩ := Finset.mem_image.mp he
      subst p
      exact mem_repairNeighbors_reverse _ _ v z hv

/-- Counting distinct neighbors, with repeated exchange/repair edges
removed by the finite-set union, gives exactly the source bound. -/
theorem fullNeighbors_card_le (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (hB : ∀ i j,firstPaperSmall r c U i j=true → B i j=U)
    (v : SmallProfile (firstPaperSmall r c U)) :
    (fullNeighbors r c U L B hB v).card ≤ 5*(Fintype.card (Cells (firstPaperSmall r c U)))^2+1 := by
  let x := fun z : PositiveDefects (firstPaperSmall r c U) B r c L => naturalProfile z.val
  let y := fun z : PositiveDefects (firstPaperSmall r c U) B r c L =>
    rawChoice (firstPaperSmall r c U) U (wordChoices (firstPaperSmall r c U) U (repairWord r c U L B hB z))
  have hx : Function.Injective x := by
    intro a b he
    apply Subtype.ext
    exact naturalProfile_injective _ B he
  have hy : Function.Injective (fun z => (defectLabels _ B r c L z,y z)) := by
    intro a b he
    have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    dsimp only at hl hr
    have hw : repairWord r c U L B hB a=repairWord r c U L B hB b :=
      (wordChoices (firstPaperSmall r c U) U).injective
        (rawChoice_injective (firstPaperSmall r c U) U hr)
    exact repairWord_type_injective r c U L B hB (Prod.ext hl hw)
  have hr := repairNeighbors_card_le x y hx (defectLabels _ B r c L) hy v
  have hc := exchangeCandidates_card_le v
  have hs := (Finset.card_le_card (fullNeighbors_subset r c U L B hB v)).trans (Finset.card_union_le _ _)
  change (fullNeighbors r c U L B hB v).card ≤ (exchangeCandidates v).card+(repairNeighbors x y v).card at hs
  have hcoord : Fintype.card (LargePairEnumeration.SmallView (fun a : I×J => firstPaperSmall r c U a.1 a.2))=
      2*Fintype.card (Cells (firstPaperSmall r c U)) := by
    change Fintype.card (Cells (firstPaperSmall r c U)×Bool)=_
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  rw [Fintype.card_prod] at hr
  change (repairNeighbors x y v).card ≤ _ at hr
  rw [hcoord] at hc
  nlinarith

end ContingencyTables.SmallGraphProfiles

end OAI


