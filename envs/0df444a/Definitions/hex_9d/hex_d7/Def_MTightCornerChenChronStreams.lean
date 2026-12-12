-- Prove2me | Definitions.hex_9d.hex_d7.Def_MTightCornerChenChronStreams
-- name    : MTightCornerChenChronStreams
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:28:20.148947+00:00
-- url     : https://prove2.me/theorems/9dd71c19-aa24-5f0b-ba0f-fae7268f6747
-- title:
--   Matroid prophet module Submission.TightCorner.ChenChronStreams
-- statement:
--   Module `Submission.TightCorner.ChenChronStreams` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenChronStreams.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_c4.hex_2f.Def_MTightCornerChenBatches
import Definitions.hex_bb.hex_aa.Def_MTightCornerChenScoreSchedule
import Definitions.hex_b5.hex_84.Def_MOAIProbabilityMatroidProphetResidualTimeline

set_option maxHeartbeats 2000000

/-! The actual four-band clocks on the existing occurrence streams. The same
label's generator score changes by one stride exactly when its parity rounds up. -/

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

abbrev ChenFirstOld {n : ℕ} (F : ℤ → Set (Fin n)) (a : ℤ) :=
  BlockOld (fun k : IntWindow a => F k.val)

abbrev ChenPhaseOld {n : ℕ} (F : ℤ → Set (Fin n)) (a : ℤ) (ε : Fin 2)
    (K : ParityWindow a ε → Set (Fin n)) :=
  BlockOld (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)

def chenFirstTime {n : ℕ} {a : ℤ} {F : ℤ → Set (Fin n)} {G : Type*}
    (g : G → Fin n) (ν : G → ℤ) : ChenFirstOld F a ⊕ G → ℕ
  | .inl o => chenScoreExponent (chenChronStage a (blockOldStage o).val) 2 (blockOldLabel o)
  | .inr i => chenScoreExponent (chenChronStage a (ν i)) 3 (g i)

def chenPhaseTime {n : ℕ} {a : ℤ} {ε : Fin 2} {F : ℤ → Set (Fin n)}
    {K : ParityWindow a ε → Set (Fin n)} {G Z : Type*}
    (g : G → Fin n) (z : Z → Fin n) (ν : G → ℤ) (β : Z → ParityWindow a ε) :
    ChenPhaseOld F a ε K ⊕ (G ⊕ Z) → ℕ
  | .inl o =>
    let p := ofLex (blockOldStage o)
    chenScoreExponent (chenChronStage a p.1.val.val) (if p.2 then 2 else 0) (blockOldLabel o)
  | .inr (.inl i) => chenScoreExponent (chenChronStage a (roundParity ε (ν i))) 3 (g i)
  | .inr (.inr i) => chenScoreExponent (chenChronStage a (β i).val.val) 1 (z i)

/-- Both exact clocks preserve the fixed order of the old stream. This is
needed separately from chronology between stages: contraction also sees the
order of the old labels inside any single stage. -/
theorem chenFirstTime_strictMono_old {n : ℕ} {a : ℤ} {F : ℤ → Set (Fin n)} {G : Type*}
    (g : G → Fin n) (ν : G → ℤ) :
    StrictMono (fun o : ChenFirstOld F a => chenFirstTime g ν (.inl o)) := by
  intro p q h
  change p.val < q.val at h
  change chenScoreExponent (chenChronStage a (blockOldStage p).val) 2 (blockOldLabel p) <
    chenScoreExponent (chenChronStage a (blockOldStage q).val) 2 (blockOldLabel q)
  rcases Prod.Lex.toLex_lt_toLex.mp h with hs | ⟨hs, hl⟩
  · exact chenScoreExponent_stage_lt
      ((chenChronStage_lt_iff (blockOldStage p).property.1 (blockOldStage q).property.1).mpr hs)
  · change blockOldStage p = blockOldStage q at hs
    rw [hs]
    exact chenScoreExponent_label_lt hl

theorem chenPhaseTime_strictMono_old {n : ℕ} {a : ℤ} {ε : Fin 2} {F : ℤ → Set (Fin n)}
    {K : ParityWindow a ε → Set (Fin n)} {G Z : Type*}
    (g : G → Fin n) (z : Z → Fin n) (ν : G → ℤ) (β : Z → ParityWindow a ε) :
    StrictMono (fun o : ChenPhaseOld F a ε K =>
      chenPhaseTime (F := F) (K := K) g z ν β (.inl o)) := by
  intro p q h
  change p.val < q.val at h
  let u := ofLex (blockOldStage p)
  let v := ofLex (blockOldStage q)
  change chenScoreExponent (chenChronStage a u.1.val.val) (if u.2 then 2 else 0) (blockOldLabel p) <
    chenScoreExponent (chenChronStage a v.1.val.val) (if v.2 then 2 else 0) (blockOldLabel q)
  rcases Prod.Lex.toLex_lt_toLex.mp h with hs | ⟨hs, hl⟩
  · change toLex u < toLex v at hs
    rcases Prod.Lex.toLex_lt_toLex.mp hs with hd | ⟨hd, hb⟩
    · exact chenScoreExponent_stage_lt
        ((chenChronStage_lt_iff u.1.val.property.1 v.1.val.property.1).mpr hd)
    · rw [hd]
      apply chenScoreExponent_band_lt
      cases hu : u.2 <;> cases hv : v.2 <;> simp_all
      exact (show ¬ (true < false) by decide) hb
  · change blockOldStage p = blockOldStage q at hs
    have huv : u = v := congrArg ofLex hs
    rw [huv]
    exact chenScoreExponent_label_lt hl

/-- First-stream band order; strict chronology is independent of all label ordering. -/
theorem chenFirstTime_chron {n : ℕ} {a : ℤ} {F : ℤ → Set (Fin n)} {G : Type*}
    (g : G → Fin n) (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0)
    (p q : ChenFirstOld F a ⊕ G)
    (h : blockStage (fun k : IntWindow a => F k.val) (windowPlacement a ν hν) p <
      blockStage (fun k : IntWindow a => F k.val) (windowPlacement a ν hν) q) :
    chenFirstTime g ν p < chenFirstTime g ν q := by
  have hlt {u v : IntWindow a} {b c : Fin 4} {e f : Fin n} (huv : u < v) :
      chenScoreExponent (chenChronStage a u.val) b e <
        chenScoreExponent (chenChronStage a v.val) c f := by
    have hu : a - 2 ≤ u.val := u.property.1
    have hv : a - 2 ≤ v.val := v.property.1
    have huv' : u.val < v.val := huv
    apply chenScoreExponent_stage_lt
    unfold chenChronStage
    omega
  cases p <;> cases q <;> exact hlt h

/-- The first clock is injective when each generator label has one occurrence. -/
theorem chenFirstTime_injective {n : ℕ} {a : ℤ} {F : ℤ → Set (Fin n)} {G : Type*}
    (g : G → Fin n) (ν : G → ℤ) (_hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0)
    (hg : Function.Injective g) : Function.Injective (chenFirstTime (a := a) (F := F) g ν) := by
  intro p q hpq
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      obtain ⟨hdate, _, hlab⟩ := chenScoreExponent_key_eq hpq
      have hp : a - 2 ≤ (blockOldStage p).val := (blockOldStage p).property.1
      have hq : a - 2 ≤ (blockOldStage q).val := (blockOldStage q).property.1
      have hs : blockOldStage p = blockOldStage q := by
        apply Subtype.ext
        unfold chenChronStage at hdate
        omega
      exact congrArg Sum.inl (Subtype.ext (congrArg toLex (Prod.ext hs hlab)))
    | inr q =>
      have hb : (2 : Fin 4) = 3 := (chenScoreExponent_key_eq hpq).2.1
      exact ((by decide : (2 : Fin 4) ≠ 3) hb).elim
  | inr p =>
    cases q with
    | inl q =>
      have hb : (2 : Fin 4) = 3 := (chenScoreExponent_key_eq hpq.symm).2.1
      exact ((by decide : (2 : Fin 4) ≠ 3) hb).elim
    | inr q => exact congrArg Sum.inr (hg (chenScoreExponent_key_eq hpq).2.2)

/-- Exact magnitudes for generators shared by the two streams. No affine change
is needed for on-parity generators; all off-parity generators share one stride. -/
theorem chenPhaseTime_generator_eq {n : ℕ} {a : ℤ} {ε : Fin 2} {F : ℤ → Set (Fin n)}
    {K : ParityWindow a ε → Set (Fin n)} {G Z : Type*}
    (g : G → Fin n) (z : Z → Fin n) (ν : G → ℤ) (β : Z → ParityWindow a ε)
    (i : G) (hi : a ≤ ν i) :
    chenPhaseTime (ε := ε) (F := F) (K := K) g z ν β (.inr (.inl i)) =
      chenFirstTime (a := a) (F := F) g ν (.inr i) +
        (if ν i % 2 = (ε.val : ℤ) then 0 else 8 * n) := by
  by_cases hm : ν i % 2 = (ε.val : ℤ)
  · simp [chenPhaseTime, chenFirstTime, roundParity, hm]
  · simpa [chenPhaseTime, chenFirstTime, roundParity, hm] using
      chenScoreExponent_int_shift (m := n) (show a - 2 ≤ ν i by omega) 3 (g i)

/-- A birth batch from the common cumulative path is entirely retained in the
first stream. The case of other generators at the same date uses within-batch
independence, not the fact that the target label is outside the preceding flat. -/
theorem chen_first_stream_retained {n : ℕ} {a : ℤ} {G : Type*} [Fintype G]
    (M : Matroid (Fin n)) (hE : M.E = univ) (F X : ℤ → Set (Fin n)) (hF : Monotone F)
    (g : G → Fin n) (hg : Function.Injective g) (τ : G → ℕ)
    (hX : ∀ k, X k = generatedPath M F g (fun p => a + τ p) k)
    (B R K : ℕ → Set (Fin n)) (i : G) (j : ℕ) (hj : τ i = j)
    (hB : M.IsBasis (B j) (R j)) (hI : M.Indep (B j ∪ K j))
    (hi : g i ∈ K j \ M.closure (R j))
    (hFj : F (a + j) ⊆ M.closure (R j))
    (hXj : 0 < j → X (a + j - 1) ⊆ M.closure (R j))
    (hK : ∀ p, τ p = j → g p ∈ K j) :
    let label := blockLabel (fun k : IntWindow a => F k.val) g
    let time := chenFirstTime (a := a) (F := F) g (fun p => a + τ p)
    Sum.inr i ∈ keptOccurrences M label time := by
  classical
  let label := blockLabel (fun k : IntWindow a => F k.val) g
  let time := chenFirstTime (a := a) (F := F) g (fun p => a + τ p)
  apply chen_retained_of_earlier_in_base_or_batch M label time (.inr i) (R j) (B j) (K j) hB hI hi
  intro p hp
  cases p with
  | inl p =>
    left
    let k := blockOldStage p
    have hkl : a - 2 ≤ k.val := k.property.1
    have hk : k.val ≤ a + j := by
      by_contra! hbad
      have hlt : chenChronStage a (a + (τ i : ℤ)) < chenChronStage a k.val := by
        unfold chenChronStage
        omega
      exact (not_lt_of_gt (chenScoreExponent_stage_lt hlt)) hp
    apply hFj (hF hk ?_)
    exact p.property
  | inr p =>
    change chenScoreExponent (chenChronStage a (a + (τ p : ℤ))) 3 (g p) <
      chenScoreExponent (chenChronStage a (a + (τ i : ℤ))) 3 (g i) at hp
    have he := chenScoreExponent_lt_iff.mp hp
    rcases he with he | ⟨he, hs⟩
    · left
      have hdate : τ p < j := by unfold chenChronStage at he; omega
      apply hXj (by omega)
      rw [hX, generatedPath]
      exact M.subset_closure _ (by simp [hE])
        (Or.inr ⟨p, show a + (τ p : ℤ) ≤ a + (j : ℤ) - 1 by omega, rfl⟩)
    · right
      have hdate : τ p = j := by unfold chenChronStage at he; omega
      refine ⟨hK p hdate, ?_⟩
      change g p ≠ g i
      rintro heq
      exact (by simpa [heq] using hs)

/-- Instantiate first-stream retention with the actual nominal density batches.
The only generators are the finite subtype of the budgeted set; each occurrence
therefore has one label, one birth and the corresponding independent extension. -/
theorem chen_nominal_first_stream {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set (Fin n)) (h : ℕ) :
    let a := activation h
    let F := guardedPath M hE κ D C h
    let X := nominalPath M hE κ D C h
    ∃ G : Set (Fin n), ∃ τ : Fin n → ℕ,
      G ⊆ D h ∧ κ * G.ncard ≤ (D h).ncard ∧
      (∀ i : G, a ≤ a + (τ i.val : ℤ) ∧ a + (τ i.val : ℤ) ≤ 0) ∧
      (∀ i : G, τ i.val ≠ 1) ∧
      letI : Fintype G := Fintype.ofFinite G
      let g : G → Fin n := Subtype.val
      let ν : G → ℤ := fun i => a + τ i.val
      (∀ k, X k = generatedPath M F g ν k) ∧
      M.Indep (g '' {i : G | τ i.val = 0}) ∧
      ∀ i : G, Sum.inr i ∈ keptOccurrences M
        (blockLabel (fun k : IntWindow a => F k.val) g)
        (chenFirstTime (a := a) (F := F) g ν) := by
  classical
  let a := activation h
  let F := guardedPath M hE κ D C h
  let X := nominalPath M hE κ D C h
  let P := fun j : ℕ => F (a + j)
  let R := densityPathPriorFlat M hE κ (D h) P
  obtain ⟨B, K, G, τ, hG, hbudget, ht, hb, hgap, hB, hI, hK, htime⟩ :=
    chen_nominal_birth_batches M hE κ hκ D C h
  letI : Fintype G := Fintype.ofFinite G
  let g : G → Fin n := Subtype.val
  let ν : G → ℤ := fun i => a + τ i.val
  have hn (i : G) : a ≤ ν i ∧ ν i ≤ 0 := by
    have hh := ht i.val i.property
    have hhor : a + (pathHorizon h : ℤ) = 0 := activation_add_horizon h
    dsimp only [ν]
    omega
  have hnot (i : G) : τ i.val ≠ 1 := by
    intro hi
    have hKi : i.val ∈ K (τ i.val) := by
      rw [hb _ (ht _ i.property)]
      exact ⟨i.property, rfl⟩
    rw [hi, hgap] at hKi
    exact False.elim hKi
  have hX (k : ℤ) : X k = generatedPath M F g ν k := by
    have hset : timedGeneratorSet G τ a k = g '' {i | ν i ≤ k} := by
      ext e
      constructor
      · rintro ⟨he, hv⟩
        exact ⟨⟨e, he⟩, hv, rfl⟩
      · rintro ⟨i, hv, rfl⟩
        exact ⟨i.property, hv⟩
    change X k = M.closure (F k ∪ _)
    rw [← hset]
    exact htime k
  have hzero : (0 : ℕ) ≤ pathHorizon h := Nat.zero_le _
  have hA : M.Indep (g '' {i : G | τ i.val = 0}) := by
    apply (hI 0 hzero).subset
    rintro _ ⟨i, hi, rfl⟩
    exact Or.inr ((Set.ext_iff.mp (hb 0 hzero) (g i)).mpr ⟨i.property, hi⟩)
  refine ⟨G, τ, hG, hbudget, hn, hnot, hX, hA, ?_⟩
  intro i
  let j := τ i.val
  have hj := ht i.val i.property
  have hi : i.val ∈ K j := by
    rw [hb j hj]
    exact ⟨i.property, rfl⟩
  have hprior (hj0 : 0 < j) : R j = M.closure (F (a + j) ∪ X (a + j - 1)) := by
    have ht' : activation h ≤ a + (j : ℤ) - 1 := by dsimp only [a]; omega
    have hs : a + ((j - 1 : ℕ) : ℤ) = a + (j : ℤ) - 1 := by omega
    simp [R, densityPathPriorFlat, show j ≠ 0 by omega, P, hs, X, nominalPath,
      densityEnabled, ht', F]
  apply chen_first_stream_retained M hE F X (guardedPath_mono M hE κ D C h) g
    Subtype.val_injective (fun p => τ p.val) hX B R K i j rfl (hB j hj) (hI j hj)
    ⟨hi, (hK j hj hi).2⟩
  · by_cases hj0 : j = 0
    · simp only [hj0, R, P, densityPathPriorFlat, if_true, M.closure_closure]
      exact M.subset_closure _ (by simp [hE])
    · rw [hprior (Nat.pos_of_ne_zero hj0), M.closure_closure]
      exact subset_union_left.trans (M.subset_closure _ (by simp [hE]))
  · intro hj0
    rw [hprior hj0, M.closure_closure]
    exact subset_union_right.trans (M.subset_closure _ (by simp [hE]))
  · intro p hp
    rw [hb j hj]
    exact ⟨p.property, hp⟩

/-- Both sub-stages of a parity endpoint are refined in their original order:
competitors and witnesses precede incoming-flat labels and generators. -/
theorem chenPhaseTime_chron {n : ℕ} {a : ℤ} {ε : Fin 2} {F : ℤ → Set (Fin n)}
    {K : ParityWindow a ε → Set (Fin n)} {G Z : Type*}
    (g : G → Fin n) (z : Z → Fin n) (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0)
    (β : Z → ParityWindow a ε) (p q : ChenPhaseOld F a ε K ⊕ (G ⊕ Z))
    (h : blockStage (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
      (phasePlacement (parityPlacement a ε ν hν) β) p <
      blockStage (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
      (phasePlacement (parityPlacement a ε ν hν) β) q) :
    chenPhaseTime (F := F) (K := K) g z ν β p < chenPhaseTime (F := F) (K := K) g z ν β q := by
  let A := phaseOld (fun b : ParityWindow a ε => F b.val.val) K
  let O := ChenPhaseOld F a ε K ⊕ (G ⊕ Z)
  let key (o : O) := ofLex (blockStage A (phasePlacement (parityPlacement a ε ν hν) β) o)
  let band (o : O) : Fin 4 := match o with
    | .inl _ => if (key o).2 then 2 else 0
    | .inr (.inl _) => 3
    | .inr (.inr _) => 1
  let label : O → Fin n := blockLabel A (Sum.elim g z)
  have hkey (o : O) : chenPhaseTime (F := F) (K := K) g z ν β o =
      chenScoreExponent (chenChronStage a (key o).1.val.val) (band o) (label o) := by
    rcases o with o | (o | o) <;> rfl
  have hband (o : O) : if (key o).2 then 2 ≤ (band o).val else (band o).val < 2 := by
    rcases o with o | (o | o)
    · change (if (key (.inl o)).2 then 2 ≤ ((if (key (.inl o)).2 then 2 else 0 : Fin 4)).val
        else ((if (key (.inl o)).2 then 2 else 0 : Fin 4)).val < 2)
      cases (key (.inl o)).2 <;> decide
    · change (if true then 2 ≤ (3 : Fin 4).val else (3 : Fin 4).val < 2)
      decide
    · change (if false then 2 ≤ (1 : Fin 4).val else (1 : Fin 4).val < 2)
      decide
  rw [hkey, hkey]
  rcases Prod.Lex.toLex_lt_toLex.mp h with hlt | ⟨heq, hbool⟩
  · have hl : (key p).1.val.val < (key q).1.val.val := hlt
    apply chenScoreExponent_stage_lt
    exact (chenChronStage_lt_iff (key p).1.val.property.1 (key q).1.val.property.1).mpr hl
  · have hk : (key p).1 = (key q).1 := heq
    have hbits : (key p).2 = false ∧ (key q).2 = true := by
      change (key p).2 < (key q).2 at hbool
      cases hp : (key p).2 <;> cases hq : (key q).2 <;> simp_all
      exact (show ¬ (true < false) by decide) hbool
    rw [hk]
    apply chenScoreExponent_band_lt
    have hp : (band p).val < 2 := by simpa only [hbits.1, Bool.false_eq_true, ite_false] using hband p
    have hq : 2 ≤ (band q).val := by simpa only [hbits.2, ite_true] using hband q
    exact hp.trans_le hq

/-- Distinct labels within each movable list, together with the four bands,
make the phase clock injective. Generator and witness labels need not be
compared with each other: their bands are disjoint. -/
theorem chenPhaseTime_injective {n : ℕ} {a : ℤ} {ε : Fin 2} {F : ℤ → Set (Fin n)}
    {K : ParityWindow a ε → Set (Fin n)} {G Z : Type*}
    (g : G → Fin n) (z : Z → Fin n) (ν : G → ℤ) (β : Z → ParityWindow a ε)
    (hg : Function.Injective g) (hz : Function.Injective z) :
    Function.Injective (chenPhaseTime (F := F) (K := K) g z ν β) := by
  let band (o : ChenPhaseOld F a ε K) : Fin 4 := if (ofLex (blockOldStage o)).2 then 2 else 0
  have band_not_one (o : ChenPhaseOld F a ε K) : band o ≠ 1 := by
    dsimp [band]
    split <;> decide
  have band_not_three (o : ChenPhaseOld F a ε K) : band o ≠ 3 := by
    dsimp [band]
    split <;> decide
  rintro (p | (p | p)) (q | (q | q)) h
  · let u := ofLex (blockOldStage p)
    let v := ofLex (blockOldStage q)
    change chenScoreExponent (chenChronStage a u.1.val.val) (band p) (blockOldLabel p) =
      chenScoreExponent (chenChronStage a v.1.val.val) (band q) (blockOldLabel q) at h
    obtain ⟨ht, hb, hl⟩ := chenScoreExponent_key_eq h
    have hu := chenChronStage_cast u.1.val.property.1
    have hv := chenChronStage_cast v.1.val.property.1
    have hstage : u.1 = v.1 := by
      apply Subtype.ext
      apply Subtype.ext
      omega
    have hbit : u.2 = v.2 := by
      change (if u.2 then 2 else 0 : Fin 4) = (if v.2 then 2 else 0 : Fin 4) at hb
      cases hU : u.2 <;> cases hV : v.2 <;> simp_all
    have hs : blockOldStage p = blockOldStage q := congrArg toLex (Prod.ext hstage hbit)
    exact congrArg Sum.inl (Subtype.ext (congrArg toLex (Prod.ext hs hl)))
  · exact (band_not_three p (chenScoreExponent_key_eq h).2.1).elim
  · exact (band_not_one p (chenScoreExponent_key_eq h).2.1).elim
  · exact (band_not_three q (chenScoreExponent_key_eq h.symm).2.1).elim
  · exact congrArg (fun i => Sum.inr (Sum.inl i)) (hg (chenScoreExponent_key_eq h).2.2)
  · exact ((by decide : (3 : Fin 4) ≠ 1) (chenScoreExponent_key_eq h).2.1).elim
  · exact (band_not_one q (chenScoreExponent_key_eq h.symm).2.1).elim
  · exact ((by decide : (1 : Fin 4) ≠ 3) (chenScoreExponent_key_eq h).2.1).elim
  · exact congrArg (fun i => Sum.inr (Sum.inr i)) (hz (chenScoreExponent_key_eq h).2.2)

/-- The witness scan retains every layer witness before the generators at that
endpoint. The upstream stage-prefix identity accounts for all earlier layers; at
this endpoint the only additional witness labels are different members of its batch. -/
theorem chen_phase_witness_retained {n : ℕ} {a : ℤ} {ε : Fin 2} {G Z : Type*}
    [Fintype G] [Fintype Z] (M : Matroid (Fin n)) (hE : M.E = univ)
    (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (hK : ∀ b, K b ⊆ F b.val.val) (g : G → Fin n) (z : Z → Fin n) (hzi : Function.Injective z)
    (ν : G → ℤ) (hν : ∀ i, a ≤ ν i ∧ ν i ≤ 0) (β : Z → ParityWindow a ε)
    (hz : ∀ w, z w ∈ generatedPath M F g ν (β w).val.val) (w : Z)
    (B W : Set (Fin n))
    (hW : z '' {p | β p = β w} = W)
    (hB : M.IsBasis B (lowerPath M (fun b : ParityWindow a ε => F b.val.val) g
      (parityPlacement a ε ν hν) (β w) ∪ K (β w)))
    (hI : M.Indep (B ∪ W))
    (hw : z w ∉ M.closure (lowerPath M (fun b : ParityWindow a ε => F b.val.val) g
      (parityPlacement a ε ν hν) (β w) ∪ K (β w))) :
    Sum.inr (Sum.inr w) ∈ keptOccurrences M
      (blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K) (Sum.elim g z))
      (chenPhaseTime (F := F) (K := K) g z ν β) := by
  classical
  let FP := fun b : ParityWindow a ε => F b.val.val
  let θ := parityPlacement a ε ν hν
  let b := β w
  let R := lowerPath M FP g θ b ∪ K b
  let T := ChenPhaseOld F a ε K ⊕ (G ⊕ Z)
  let label : T → Fin n := blockLabel (phaseOld FP K) (Sum.elim g z)
  let time : T → ℕ := chenPhaseTime (F := F) (K := K) g z ν β
  let o : T := .inr (.inr w)
  have how : label o ∈ W \ M.closure R := by
    refine ⟨?_, hw⟩
    rw [← hW]
    exact ⟨w, rfl, rfl⟩
  apply chen_retained_of_earlier_in_base_or_batch M label time o R B W hB hI how
  intro p hp
  have hstage : blockStage (phaseOld FP K) (phasePlacement θ β) p ≤ toLex (b, false) := by
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_gt (chenPhaseTime_chron g z ν hν β o p hlt)) hp
  have hR_left : lowerPath M FP g θ b ⊆ M.closure R :=
    subset_union_left.trans (M.subset_closure _ (by simp [hE]))
  have hOld (p' : ChenPhaseOld F a ε K) (hs :
      blockStage (phaseOld FP K) (phasePlacement θ β) (.inl p') ≤ toLex (b, false)) :
      label (.inl p') ∈ M.closure R := by
    let key := ofLex (blockOldStage p')
    have he' : blockOldLabel p' ∈ phaseOld FP K (toLex (key.1, key.2)) := p'.property
    rcases Prod.Lex.toLex_le_toLex.mp hs with hc | ⟨hc, hbool⟩
    · have hf : blockOldLabel p' ∈ FP key.1 := by
        cases hbit : key.2 with
        | false => exact hK _ (by simpa [phaseOld, hbit] using he')
        | true => simpa [phaseOld, hbit] using he'
      apply hR_left
      apply M.subset_closure _ (by simp [hE])
      exact Or.inl (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hc, hf⟩⟩)
    · have hb : key.2 = false := le_antisymm hbool bot_le
      change key.1 = b at hc
      have hk : blockOldLabel p' ∈ K b := by simpa [phaseOld, hb, hc] using he'
      exact M.subset_closure _ (by simp [hE]) (Or.inr hk)
  cases p with
  | inl p => exact Or.inl (hOld p hstage)
  | inr p =>
    cases p with
    | inl p =>
      left
      apply hR_left
      apply M.subset_closure _ (by simp [hE])
      have hc : θ p < b := (Prod.Lex.toLex_le_toLex.mp hstage).elim id
        (fun h => (show ¬ ((true : Bool) ≤ false) by decide).elim h.2)
      exact Or.inr ⟨p, hc, rfl⟩
    | inr p =>
      have hle : β p ≤ b := (Prod.Lex.toLex_le_toLex.mp hstage).elim le_of_lt (fun h => h.1.le)
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        apply hR_left
        apply upperPath_subset_lowerPath M FP g θ hlt
        rw [parity_upperPath]
        exact hz p
      · right
        have hne : p ≠ w := fun hpw => by subst p; exact (lt_irrefl _) hp
        exact ⟨hW ▸ (show z p ∈ z '' {i | β i = b} from ⟨p, heq, rfl⟩),
          fun h => hne (hzi h)⟩

/-- The activation batch is retained on both parities. At its rounded endpoint
there are only loops and members of the same independent batch. The gap rules
out later generators, and witnesses start strictly after this endpoint. -/
theorem chen_phase_activation_retained {n : ℕ} {a : ℤ} {ε : Fin 2} {G Z : Type*}
    [Fintype G] [Fintype Z] (M : Matroid (Fin n)) (hE : M.E = univ)
    (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (hK : ∀ b, K b ⊆ F b.val.val) (g : G → Fin n) (z : Z → Fin n)
    (τ : G → ℕ) (hgap : ∀ p, τ p ≠ 1) (β : Z → ParityWindow a ε)
    (hβ : ∀ w, a + 2 ≤ (β w).val.val)
    (hF : ∀ k ≤ a + 1, F k ⊆ M.closure ∅)
    (hA : M.Indep (g '' {p | τ p = 0})) (i : G) (hi : τ i = 0) :
    Sum.inr (Sum.inl i) ∈ keptOccurrences M
      (blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K) (Sum.elim g z))
      (chenPhaseTime (F := F) (K := K) g z (fun p => a + τ p) β) := by
  classical
  let T := ChenPhaseOld F a ε K ⊕ (G ⊕ Z)
  let label : T → Fin n := blockLabel (phaseOld (fun b => F b.val.val) K) (Sum.elim g z)
  let time : T → ℕ := chenPhaseTime (F := F) (K := K) g z (fun p => a + τ p) β
  let o : T := .inr (.inl i)
  let A := g '' {p | τ p = 0}
  apply retained_of_independent_generator_over_span M label time o ∅ A
    (by simpa only [empty_union] using hA) (show g i ∈ A from ⟨i, hi, rfl⟩) (by simp)
  have htime : time o = chenScoreExponent (chenChronStage a (roundParity ε a)) 3 (g i) := by
    change chenScoreExponent (chenChronStage a (roundParity ε (a + (τ i : ℤ)))) 3 (g i) = _
    simp [hi]
  have ha := roundParity_bounds ε a
  have hdate {k : ℤ} (hk : a - 2 ≤ k) {band : Fin 4} {e : Fin n}
      (ht : chenScoreExponent (chenChronStage a k) band e < time o) : k ≤ roundParity ε a := by
    by_contra! hbad
    rw [htime] at ht
    exact (not_lt_of_gt (chenScoreExponent_stage_lt
      ((chenChronStage_lt_iff (show a - 2 ≤ roundParity ε a by omega) hk).mpr hbad))) ht
  intro p hp
  rcases p with p | (p | p)
  · let key := ofLex (blockOldStage p)
    have hk : key.1.val.val ≤ roundParity ε a := hdate key.1.val.property.1 hp
    have he : blockOldLabel p ∈ phaseOld (fun b : ParityWindow a ε => F b.val.val) K
        (toLex (key.1, key.2)) := p.property
    have hf : blockOldLabel p ∈ F key.1.val.val := by
      cases hb : key.2 with
      | false => exact hK _ (by simpa [phaseOld, hb] using he)
      | true => simpa [phaseOld, hb] using he
    exact M.closure_subset_closure subset_union_left (hF _ (hk.trans ha.2) hf)
  · have hb := roundParity_bounds ε (a + (τ p : ℤ))
    have hk : roundParity ε (a + (τ p : ℤ)) ≤ roundParity ε a :=
      hdate (show a - 2 ≤ roundParity ε (a + (τ p : ℤ)) by omega) hp
    have hp0 : τ p = 0 := chen_activation_only_at_first_endpoint a ε (τ p) (hgap p)
      (show a + (τ p : ℤ) ≤ roundParity ε a from hb.1.trans hk)
    have hne : g p ≠ g i := by
      intro heq
      apply (lt_irrefl (time o))
      have hlt : time (Sum.inr (Sum.inl p)) < time (Sum.inr (Sum.inl i)) := hp
      have htime_i : time (Sum.inr (Sum.inl i)) =
          chenScoreExponent (chenChronStage a (roundParity ε (a + (τ i : ℤ)))) 3 (g i) := rfl
      have htime_p : time (Sum.inr (Sum.inl p)) =
          chenScoreExponent (chenChronStage a (roundParity ε (a + (τ p : ℤ)))) 3 (g p) := rfl
      rw [htime_i, htime_p, hi, hp0, heq] at hlt
      exact (lt_irrefl _ hlt).elim
    exact M.mem_closure_of_mem' (Or.inr ⟨⟨p, hp0, rfl⟩, hne⟩) (by simp [hE])
  · have hk : (β p).val.val ≤ roundParity ε a := hdate (β p).val.property.1 hp
    have hw := hβ p
    omega

/-- At and before the first endpoint the actual guarded path consists of loops. -/
theorem chen_guarded_first_endpoint_loops {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set (Fin n)) (h : ℕ) (k : ℤ) (hk : k ≤ activation h + 1) :
    guardedPath M hE κ D C h k ⊆ M.closure ∅ := by
  have he : k < -3 * (h : ℤ) - 1 := by unfold activation at hk; omega
  rw [guardedPath_early M hE κ D C h he]

/-- A retained occurrence is itself a pivot for its label. -/
theorem chen_retained_self_pivot {α O : Type*} [Fintype O] [DecidableEq O]
    (M : Matroid α) (label : O → α) (time : O → ℕ) (o : O) (hE : label o ∈ M.E)
    (ho : o ∈ keptOccurrences M label time) : IsPivot M label time (label o) o := by
  classical
  have hn : label o ∉ M.closure (label '' {p | time p < time o}) := by
    simpa only [keptOccurrences, Finset.mem_filter, Finset.mem_univ, true_and] using ho
  exact ⟨M.mem_closure_of_mem' ⟨o, show time o ≤ time o from le_rfl, rfl⟩ hE, hn⟩

end TightCorner


