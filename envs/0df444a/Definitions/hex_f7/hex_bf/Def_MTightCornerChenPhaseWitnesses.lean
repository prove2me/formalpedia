-- Prove2me | Definitions.hex_f7.hex_bf.Def_MTightCornerChenPhaseWitnesses
-- name    : MTightCornerChenPhaseWitnesses
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:10:48.41647+00:00
-- url     : https://prove2.me/theorems/f7bf59ff-1494-5db1-bc7f-32244e819ed2
-- title:
--   Matroid prophet module Submission.TightCorner.ChenPhaseWitnesses
-- statement:
--   Module `Submission.TightCorner.ChenPhaseWitnesses` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenPhaseWitnesses.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_15.hex_96.Def_MTightCornerResidualCredit
import Definitions.hex_3a.hex_76.Def_MTightCornerNominalGenerators
import Definitions.hex_ae.hex_93.Def_MOAIProbabilityMatroidProphetResidualDeterministic

/-! Choose the *same* independent phase witnesses for retention, capture and
accounting. Using an arbitrary rank-sized spanning set would not by itself
supply the independent extension needed by the occurrence scan. -/

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- Independent witnesses for the actual nominal layers, with the exact
pointwise charge and containment of the surviving projected residual. -/
theorem chen_phase_witnesses {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (κ : ℕ) (D C T : ℕ → Set (Fin n)) (h : ℕ) (Y : Finset (Fin n))
    (O I : Set (Fin n)) (hI : I ⊆ D h) (ε : Fin 2) (credit : Finset (Fin n))
    (hcredit : Refund M hE κ D C T h Y O ε credit) :
    let a := activation h
    let X := nominalPath M hE κ D C h
    let K := fun b : ParityWindow a ε => lowerCompetition M hE κ D C T b.val.val h
    let base := fun b : ParityWindow a ε => X (b.val.val - 2) ∪ K b
    ∃ (B W : ParityWindow a ε → Set (Fin n)) (Z : Finset (Fin n))
      (β : Z → ParityWindow a ε),
      Z ⊆ Y ∧ Disjoint (Z : Set (Fin n)) O ∧
      Z.card = nominalRankStatistic M hE κ D C T h (Y : Set (Fin n)) O ε ∧
      (∀ b, (fun z : Z => z.val) '' {z | β z = b} = W b) ∧
      (∀ b, M.IsBasis (B b) (base b) ∧ M.Indep (B b ∪ W b) ∧
        W b ⊆ (nominalLayerSet M hE κ D C h (Y : Set (Fin n)) ε b \ O) \ M.closure (base b)) ∧
      let R := integerResidual M X (groupLabel Y) a ε K (fun z : Z => z.val) β
      (∀ i ∈ R, groupLabel Y i ∈ O) ∧
      safeLayerStatistic M hE κ D C T h (Y : Set (Fin n)) I ε + credit.card ≤ κ * Z.card + R.card := by
  classical
  let a := activation h
  let X := nominalPath M hE κ D C h
  let K := fun b : ParityWindow a ε => lowerCompetition M hE κ D C T b.val.val h
  let base := fun b : ParityWindow a ε => X (b.val.val - 2) ∪ K b
  let P := nominalLayerSet M hE κ D C h (Y : Set (Fin n)) ε
  obtain ⟨B, W, hB, hW, hInd, hSpan, hsum⟩ := nominal_independent_generators M hE κ D C T h Y O ε
  have hd : Pairwise (fun b c => Disjoint (W b) (W c)) := by
    intro b c hbc
    exact (nominalLayerSet_disjoint M hE κ D C h _ ε hbc).mono
      (fun _ he => (hW b he).1.1) (fun _ he => (hW c he).1.1)
  obtain ⟨Z, hZY, _, β, hβ⟩ := collect_disjoint_witnesses W Y
    (fun b _ he => (hW b he).1.1.1) hd
  have hZ : (Z : Set (Fin n)) = ⋃ b, W b := by
    ext e
    constructor
    · intro he
      let z : Z := ⟨e, Finset.mem_coe.mp he⟩
      exact mem_iUnion.mpr ⟨β z, (hβ (β z)) ▸ (show e ∈ (fun z : Z => z.val) '' {v | β v = β z}
        from ⟨z, rfl, rfl⟩)⟩
    · intro he
      obtain ⟨b, hb⟩ := mem_iUnion.mp he
      rw [← hβ b] at hb
      obtain ⟨z, _, rfl⟩ := hb
      exact z.property
  have hZsum : Z.card = ∑ b, (W b).ncard := by
    rw [← Set.ncard_coe_finset, hZ]
    simpa only [finsum_eq_sum_of_fintype] using Set.ncard_iUnion_of_finite (fun b => Set.toFinite (W b)) hd
  have hZO : Disjoint (Z : Set (Fin n)) O := by
    rw [hZ]
    refine Set.disjoint_left.mpr ?_
    intro e he hO
    obtain ⟨b, hb⟩ := mem_iUnion.mp he
    exact (hW b hb).1.2 hO
  let R := integerResidual M X (groupLabel Y) a ε K (fun z : Z => z.val) β
  let S := nominalResidualSet M hE κ D C T h (Y : Set (Fin n)) ε W
  have hEq : R.image (groupLabel Y) = (Set.toFinite S).toFinset :=
    nominalResidualSet_eq_labeled M hE κ D C T h Y Z ε W β hβ
  refine ⟨B, W, Z, β, hZY, hZO, hZsum.trans hsum, hβ,
    fun b => ⟨hB b, hInd b, hW b⟩, ?_, ?_⟩
  · intro i hi
    have hmem : groupLabel Y i ∈ R.image (groupLabel Y) := Finset.mem_image_of_mem _ hi
    rw [hEq] at hmem
    have hs : ∀ b, P b \ O ⊆ M.closure (base b ∪ W b) := by
      intro b
      rw [← M.closure_union_closure_left_eq (base b) (W b), ← (hB b).closure_eq_closure,
        M.closure_union_closure_left_eq, hSpan b]
      exact subset_union_right.trans (M.subset_closure _ (by simp [hE]))
    exact residualUnion_subset_mask M P base W O hs ((Set.Finite.mem_toFinset _).mp hmem)
  · have hdet := safe_refund M hE κ D C T h Y I O hI ε credit hcredit W (fun b _ he => (hW b he).1)
    have hc : S.ncard ≤ R.card := by
      rw [Set.ncard_eq_toFinset_card, ← hEq]
      exact Finset.card_image_le
    rw [← hZsum] at hdet
    exact hdet.trans (Nat.add_le_add_left hc _)

end TightCorner


