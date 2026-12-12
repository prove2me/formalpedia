-- Prove2me | Definitions.hex_4c.hex_69.Def_MTightCornerChenPhaseInstance
-- name    : MTightCornerChenPhaseInstance
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:08:08.31339+00:00
-- url     : https://prove2.me/theorems/4c696922-a3cb-5da9-8aa4-f01eccc40226
-- title:
--   Matroid prophet module Submission.TightCorner.ChenPhaseInstance
-- statement:
--   Module `Submission.TightCorner.ChenPhaseInstance` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenPhaseInstance.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_9d.hex_d7.Def_MTightCornerChenChronStreams
import Definitions.hex_24.hex_c7.Def_MTightCornerChenStreamBirth
import Definitions.hex_76.hex_4f.Def_MOAIProbabilityMatroidProphetResidualLabeledFamily
import Definitions.hex_88.hex_16.Def_MOAIProbabilityMatroidProphetPathRankCost

/-! Join the actual independent witness and activation extensions with the
pivot characterization, on exactly the clocks used for the affine scores. -/

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- The actual clocks cover every nonloop projected test. The resulting two marks
recover exactly the residual that uses these witnesses, not a new choice. -/
theorem chen_phase_instance {n : ℕ} {G : Type*} [Fintype G]
    (M : Matroid (Fin n)) (hE : M.E = univ) (κ : ℕ) (D C T : ℕ → Set (Fin n)) (h : ℕ)
    (Y : Finset (Fin n)) (hY : ∀ y ∈ Y, y ∉ M.closure ∅) (O : Set (Fin n)) (ε : Fin 2)
    (g : G → Fin n) (τ : G → ℕ) (hgap : ∀ i, τ i ≠ 1)
    (hA : M.Indep (g '' {i | τ i = 0}))
    (hν : ∀ i, activation h ≤ activation h + (τ i : ℤ) ∧ activation h + (τ i : ℤ) ≤ 0)
    (hX : ∀ k, nominalPath M hE κ D C h k = generatedPath M (guardedPath M hE κ D C h)
      g (fun i => activation h + τ i) k)
    (B W : ParityWindow (activation h) ε → Set (Fin n)) (Z : Finset (Fin n))
    (β : Z → ParityWindow (activation h) ε)
    (hZW : ∀ b, (fun z : Z => z.val) '' {z | β z = b} = W b)
    (hW : ∀ b, let L := nominalPath M hE κ D C h (b.val.val - 2) ∪
        lowerCompetition M hE κ D C T b.val.val h
      M.IsBasis (B b) L ∧ M.Indep (B b ∪ W b) ∧
        W b ⊆ (nominalLayerSet M hE κ D C h (Y : Set (Fin n)) ε b \ O) \ M.closure L) :
    let a := activation h
    let F := guardedPath M hE κ D C h
    let X := nominalPath M hE κ D C h
    let K := fun b : ParityWindow a ε => lowerCompetition M hE κ D C T b.val.val h
    let ν := fun i : G => a + (τ i : ℤ)
    let old₁ := fun k : IntWindow a => F k.val
    let old₂ := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
    let label₁ := blockLabel old₁ g
    let label₂ := blockLabel old₂ (Sum.elim g (fun z : Z => z.val))
    let time₁ := chenFirstTime (F := F) g ν
    let time₂ := chenPhaseTime (F := F) (K := K) g (fun z : Z => z.val) ν β
    let stage₁ := blockStage old₁ (windowPlacement a ν hν)
    let stage₂ := blockStage old₂ (phasePlacement (parityPlacement a ε ν hν) β)
    let R := integerResidual M X (groupLabel Y) a ε K (fun z : Z => z.val) β
    (∀ z : Z, Sum.inr (Sum.inr z) ∈ keptOccurrences M label₂ time₂) ∧
    (∀ i : G, τ i = 0 → Sum.inr (Sum.inl i) ∈ keptOccurrences M label₂ time₂) ∧
    ∃ (p : Fin Y.card → ChenFirstOld F a ⊕ G) (q : Fin Y.card → ChenPhaseOld F a ε K ⊕ (G ⊕ Z)),
      (∀ i, IsPivot M label₁ time₁ (groupLabel Y i) (p i)) ∧
      (∀ i, IsPivot M label₂ time₂ (groupLabel Y i) (q i)) ∧
      ∀ i, i ∈ R ↔ validBirthMark a ε (stage₁ (p i)) = true ∧ (ofLex (stage₂ (q i))).2 = true := by
  classical
  let a := activation h
  let F := guardedPath M hE κ D C h
  let X := nominalPath M hE κ D C h
  let ν := fun i : G => a + (τ i : ℤ)
  let K := fun b : ParityWindow a ε => lowerCompetition M hE κ D C T b.val.val h
  let z : Z → Fin n := Subtype.val
  let old₁ := fun k : IntWindow a => F k.val
  let old₂ := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
  let label₁ := blockLabel old₁ g
  let label₂ := blockLabel old₂ (Sum.elim g z)
  let time₁ := chenFirstTime (F := F) (a := a) g ν
  let time₂ := chenPhaseTime (F := F) (K := K) g z ν β
  have hF : Monotone F := guardedPath_mono M hE κ D C h
  have hFe (k : ℤ) (hk : k ≤ a + 1) : F k = M.closure ∅ :=
    guardedPath_early M hE κ D C h (by dsimp [a, activation] at hk; omega)
  have hFe' (k : ℤ) (hk : k < a) : F k = M.closure ∅ := hFe k (by omega)
  have hK (b : ParityWindow a ε) : K b ⊆ F b.val.val :=
    lowerCompetition_subset_guarded M hE κ D C T b.val.val h
  have hw (w : Z) : z w ∈ W (β w) := by
    rw [← hZW (β w)]
    exact ⟨w, rfl, rfl⟩
  have hbirth (w : Z) : z w ∈ nominalLayerSet M hE κ D C h (Y : Set (Fin n)) ε (β w) :=
    ((hW (β w)).2.2 (hw w)).1.1
  have hz (w : Z) : z w ∈ generatedPath M F g ν (β w).val.val := by
    rw [← hX]
    exact (hbirth w).2.2.2.1
  have hlower (b : ParityWindow a ε) :
      lowerPath M (fun b : ParityWindow a ε => F b.val.val) g (parityPlacement a ε ν hν) b =
        X (b.val.val - 2) := by
    rw [parity_lowerPath M hE F hF a hFe', ← hX]
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have hwB := hW (β w)
    apply chen_phase_witness_retained M hE F K hK g z Subtype.val_injective ν hν β hz w
      (B (β w)) (W (β w)) (hZW (β w))
    · rw [hlower]
      exact hwB.1
    · exact hwB.2.1
    · rw [hlower]
      exact (hwB.2.2 (hw w)).2
  · exact fun i hi => chen_phase_activation_retained M hE F K hK g z τ hgap β
      (fun w => (hbirth w).2.1) (fun k hk => (hFe k hk).le) hA i hi
  · have ha : a ≤ 0 := by dsimp [a, activation]; omega
    let last₁ : IntWindow a := ⟨1, ⟨by omega, le_rfl⟩⟩
    have hb := roundParity_bounds ε 0
    let last₂ : ParityWindow a ε := ⟨⟨roundParity ε 0, ⟨by omega, by omega⟩⟩, roundParity_mod ε 0⟩
    have hcover₁ (e : Fin n) : e ∈ range label₁ := by
      have he : e ∈ F last₁.val := by
        change e ∈ guardedPath M hE κ D C h 1
        rw [guardedPath_nonnegative M hE κ D C h (show (0 : ℤ) ≤ 1 by omega)]
        exact mem_univ _
      exact ⟨Sum.inl ⟨toLex (last₁, e), he⟩, rfl⟩
    have hcover₂ (e : Fin n) : e ∈ range label₂ := by
      have he : e ∈ F last₂.val.val := by
        change e ∈ guardedPath M hE κ D C h (roundParity ε 0)
        rw [guardedPath_nonnegative M hE κ D C h hb.1]
        exact mem_univ _
      exact ⟨Sum.inl ⟨toLex (toLex (last₂, true), e), he⟩, rfl⟩
    choose p hp using fun i => exists_pivot M label₁ time₁ (hY _ (groupLabel_mem Y i))
      (M.mem_closure_of_mem' (hcover₁ (groupLabel Y i)) (by simp [hE]))
    choose q hq using fun i => exists_pivot M label₂ time₂ (hY _ (groupLabel_mem Y i))
      (M.mem_closure_of_mem' (hcover₂ (groupLabel Y i)) (by simp [hE]))
    refine ⟨p, q, hp, hq, ?_⟩
    intro i
    have h := chen_integerResidual_iff_two_pivot_marks M hE F hF a hFe' ε K hK g ν hν z β hz
      (groupLabel Y) i time₁ time₂ (chenFirstTime_chron g ν hν) (chenPhaseTime_chron g z ν hν β)
      (p i) (q i) (hp i) (hq i)
    rw [← funext hX] at h
    exact h

/-- Actual first pivot marks on generator labels. In particular activation and
active off-parity roles both have a negative first mark. -/
theorem chen_first_generator_pivot_mark {n : ℕ} {a : ℤ} {G : Type*} [Fintype G]
    (M : Matroid (Fin n)) (hE : M.E = univ) (F : ℤ → Set (Fin n)) (ε : Fin 2)
    (g : G → Fin n) (hg : Function.Injective g) (τ : G → ℕ)
    (hν : ∀ i, a ≤ a + (τ i : ℤ) ∧ a + (τ i : ℤ) ≤ 0) (i : G)
    (hgap : τ i ≠ 1) (p : ChenFirstOld F a ⊕ G) :
    let old := fun k : IntWindow a => F k.val
    let ν := fun i : G => a + (τ i : ℤ)
    let label := blockLabel old g
    let time := chenFirstTime (F := F) g ν
    let stage := blockStage old (windowPlacement a ν hν)
    Sum.inr i ∈ keptOccurrences M label time → IsPivot M label time (g i) p →
      (validBirthMark a ε (stage p) = true ↔ τ i ≠ 0 ∧ ν i % 2 = (ε.val : ℤ)) := by
  classical
  dsimp only
  intro hkeep hp
  have hself := chen_retained_self_pivot M (blockLabel (fun k : IntWindow a => F k.val) g)
    (chenFirstTime (F := F) (a := a) g (fun j => a + τ j)) (.inr i) (by simp [hE]) hkeep
  have heq := pivot_unique M _ _ (chenFirstTime_injective (F := F) g _ hν hg) hp hself
  rw [heq]
  change (decide (a + 2 ≤ a + (τ i : ℤ) ∧ a + (τ i : ℤ) ≤ 0 ∧
    (a + (τ i : ℤ)) % 2 = (ε.val : ℤ)) = true) ↔
      τ i ≠ 0 ∧ (a + (τ i : ℤ)) % 2 = (ε.val : ℤ)
  rw [decide_eq_true_eq]
  exact ⟨fun hp => ⟨by omega, hp.2.2⟩,
    fun hp => ⟨by omega, (hν i).2, hp.2⟩⟩

/-- A phase witness extends the current prefix there, so it has a negative
second pivot mark rather than merely being outside the projected residual. -/
theorem chen_witness_pivot_mark {n : ℕ} {a : ℤ} {ε : Fin 2} {G Z : Type*}
    [Fintype G] [Fintype Z] (M : Matroid (Fin n)) (hE : M.E = univ)
    (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (g : G → Fin n) (z : Z → Fin n) (hg : Function.Injective g) (hz : Function.Injective z)
    (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0) (β : Z → ParityWindow a ε)
    (i : Z) (p : ChenPhaseOld F a ε K ⊕ (G ⊕ Z)) :
    let old := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
    let label := blockLabel old (Sum.elim g z)
    let time := chenPhaseTime (F := F) (K := K) g z ν β
    let stage := blockStage old (phasePlacement (parityPlacement a ε ν hν) β)
    Sum.inr (Sum.inr i) ∈ keptOccurrences M label time → IsPivot M label time (z i) p →
      (ofLex (stage p)).2 = false := by
  classical
  dsimp only
  intro hkeep hp
  have hself := chen_retained_self_pivot M
    (blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K) (Sum.elim g z))
    (chenPhaseTime (F := F) (K := K) g z ν β) (.inr (.inr i)) (by simp [hE]) hkeep
  have heq := pivot_unique M _ _ (chenPhaseTime_injective (F := F) (K := K) g z ν β hg hz) hp hself
  rw [heq]
  rfl

end TightCorner


