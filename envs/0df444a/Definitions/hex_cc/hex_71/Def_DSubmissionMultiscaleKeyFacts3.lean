-- Prove2me | Definitions.hex_cc.hex_71.Def_DSubmissionMultiscaleKeyFacts3
-- name    : DSubmissionMultiscaleKeyFacts3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:12:10.496861+00:00
-- url     : https://prove2.me/theorems/cc71de18-9662-5f0e-a8d2-94c7a26b9a97
-- title:
--   D module Submission.Multiscale.KeyFacts
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscalePlanRects2

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # Realized keys and their rectangles

Facts linking the plan's key list to the free masks. A realized key is valid.
Inside its rectangle, a red source is automatically a source (the first-flip test
is fixed by the key), and both red sources and blue destinations have tree leaves.
The coset coordinates parametrize exactly the red sources (`srcLabel`) and the blue
destinations (`dstLabel`) of a realized rectangle. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
noncomputable section

variable {S : Shape} (B : S.Banks)

/-! ## Offsets of the local coordinates -/

theorem dOff_add_le (σ : S.Key) (p : Fin S.L) (hp : p ∈ σ.D) :
    S.dOff σ p + (S.r p - 1) ≤ S.ell σ := by
  unfold dOff ell
  rw [← Finset.sum_filter_add_sum_filter_not σ.D (fun q => q < p)]
  have hm : p ∈ σ.D.filter (fun q => ¬ q < p) := by simp [hp]
  have := Finset.single_le_sum (f := fun q => S.r q - 1) (fun _ _ => Nat.zero_le _) hm
  omega

theorem dOff_le_of_lt (σ : S.Key) (p q : Fin S.L) (hp : p ∈ σ.D) (hpq : p < q) :
    S.dOff σ p + (S.r p - 1) ≤ S.dOff σ q := by
  unfold dOff
  have hsub : insert p (σ.D.filter (fun x => x < p)) ⊆ σ.D.filter (fun x => x < q) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨hp, hpq⟩
    · exact ⟨h1, h2.trans hpq⟩
  have := Finset.sum_le_sum_of_subset (f := fun q => S.r q - 1) hsub
  rw [Finset.sum_insert (by simp)] at this
  omega

theorem dOff_unique (σ : S.Key) (i : ℕ) (p q : Fin S.L) (hp : p ∈ σ.D) (hq : q ∈ σ.D)
    (hp1 : S.dOff σ p ≤ i) (hp2 : i < S.dOff σ p + (S.r p - 1))
    (hq1 : S.dOff σ q ≤ i) (hq2 : i < S.dOff σ q + (S.r q - 1)) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · have := S.dOff_le_of_lt σ p q hp h; omega
  · exact h
  · have := S.dOff_le_of_lt σ q p hq h; omega

theorem dOff_cover (σ : S.Key) (i : ℕ) (hi : i < S.ell σ) :
    ∃ p ∈ σ.D, S.dOff σ p ≤ i ∧ i < S.dOff σ p + (S.r p - 1) := by
  classical
  let U := σ.D.biUnion fun p => Finset.Ico (S.dOff σ p) (S.dOff σ p + (S.r p - 1))
  have hcard : U.card = S.ell σ := by
    rw [Finset.card_biUnion]
    · simp [ell]
    · intro p hp q hq hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Ico] at hx hx'
      rcases lt_or_gt_of_ne hpq with h | h
      · have := S.dOff_le_of_lt σ p q hp h; omega
      · have := S.dOff_le_of_lt σ q p hq h; omega
  have hsub : U ⊆ Finset.range (S.ell σ) := by
    intro x hx
    simp only [U, Finset.mem_biUnion, Finset.mem_Ico] at hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    have := S.dOff_add_le σ p hp
    simp only [Finset.mem_range]; omega
  have heq : U = Finset.range (S.ell σ) :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have hiU : i ∈ U := by rw [heq]; simpa using hi
  simpa [U] using hiU

theorem toLocal_apply (σ : S.Key) (u : ∀ p : Fin S.L, Space (Fin (S.r p - 1))) (i : Fin (S.ell σ))
    (p : Fin S.L) (hp : p ∈ σ.D) (h1 : S.dOff σ p ≤ i.val) (h2 : i.val < S.dOff σ p + (S.r p - 1)) :
    S.toLocal σ u i = u p ⟨i.val - S.dOff σ p, by omega⟩ := by
  unfold toLocal
  split
  · rename_i q hq
    have hq' := List.find?_some hq
    simp only [decide_eq_true_eq] at hq'
    obtain ⟨hq1, hq2, hq3⟩ := hq'
    obtain rfl := S.dOff_unique σ i.val q p hq1 hp hq2 hq3 h1 h2
    rw [dif_pos (by omega)]
  · rename_i hn
    rw [List.find?_eq_none] at hn
    exact absurd (by simp [hp, h1, h2]) (hn p (List.mem_finRange p))

/-! ## Coordinates of local labels -/

theorem part_toLocal (σ : S.Key) (u : ∀ p : Fin S.L, Space (Fin (S.r p - 1))) (p : Fin S.L)
    (hp : p ∈ σ.D) : S.part σ (S.toLocal σ u) p = u p := by
  funext j
  have hlt : S.dOff σ p + j.val < S.ell σ := by have := S.dOff_add_le σ p hp; omega
  simp only [part]
  rw [dif_pos hlt, S.toLocal_apply σ u _ p hp (by simp) (by simp)]
  congr 1; ext; simp

theorem toLocal_part (σ : S.Key) (x : RectangleAction.Local (S.ell σ)) :
    S.toLocal σ (S.part σ x) = x := by
  funext i
  obtain ⟨p, hp, h1, h2⟩ := S.dOff_cover σ i.val i.isLt
  rw [S.toLocal_apply σ _ i p hp h1 h2]
  simp only [part]
  rw [dif_pos (by omega)]
  congr 1; ext; simp only; omega

theorem toLocal_congr (σ : S.Key) (u u' : ∀ p : Fin S.L, Space (Fin (S.r p - 1)))
    (h : ∀ p ∈ σ.D, u p = u' p) : S.toLocal σ u = S.toLocal σ u' := by
  funext i
  obtain ⟨p, hp, h1, h2⟩ := S.dOff_cover σ i.val i.isLt
  rw [S.toLocal_apply σ _ i p hp h1 h2, S.toLocal_apply σ _ i p hp h1 h2, h p hp]

theorem part_add (σ : S.Key) (x y : RectangleAction.Local (S.ell σ)) (p : Fin S.L) :
    S.part σ (x + y) p = S.part σ x p + S.part σ y p := by
  funext j; simp only [part, Pi.add_apply]; split_ifs <;> simp

theorem pack_injective (n : ℕ) : Function.Injective (AdaptiveDFT.FlatLabelConvolutionRAM.pack n) := by
  intro a b h
  apply (AdaptiveDFT.FlatLabelConvolutionRAM.packEquiv n).injective
  exact Fin.ext h

theorem unpack_pack (n : ℕ) (b : RectangleAction.Local n) :
    unpackLocal n (AdaptiveDFT.FlatLabelConvolutionRAM.pack n b) = b := by
  unfold unpackLocal
  have h : ∃ b', AdaptiveDFT.FlatLabelConvolutionRAM.pack n b' =
      AdaptiveDFT.FlatLabelConvolutionRAM.pack n b := ⟨b, rfl⟩
  rw [dif_pos h]
  exact pack_injective n (Classical.choose_spec h)

/-! ## Signatures of free pairs -/

theorem getD_of_findIdx? {α : Type*} {xs : List α} {q : α → Bool} {k : ℕ} (d : α)
    (h : xs.findIdx? q = some k) : q (xs.getD k d) = true := by
  obtain ⟨hlen, hq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rwa [List.getD_eq_getElem _ _ hlen]

theorem lt_of_findIdx? {α : Type*} {xs : List α} {q : α → Bool} {k : ℕ}
    (h : xs.findIdx? q = some k) : k < xs.length :=
  (List.findIdx?_eq_some_iff_getElem.mp h).1

theorem mem_diff_iff' (v w : S.Label) (p : Fin S.L) :
    p ∈ S.diff v w ↔ v p + w p ≠ 0 := by
  have : v p + w p = 0 ↔ v p = w p := by
    constructor
    · intro h
      calc v p = v p + w p + w p := by rw [add_assoc, binary_cancel, add_zero]
        _ = w p := by rw [h, zero_add]
    · intro h; rw [h]; exact binary_cancel _
  simp [diff, this]

theorem sig_src (v w : S.Label) (hcov : B.Covered v w) : B.Src (B.sig v w) v := by
  refine ⟨fun p hp => ?_, fun i => ?_⟩
  · simp [Banks.sig] at hp ⊢; simp [hp]
  · obtain ⟨k, hk, hs⟩ := hcov i
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
    change B.firstFlip (B.formAt i (S.localDiff v w i).card ((B.firstForm v w i).getD 0)) v
        (S.localDiff v w i) i = some ((B.firstFlip (B.formAt i (S.localDiff v w i).card
          ((B.firstForm v w i).getD 0)) v (S.localDiff v w i) i).getD 0)
    rw [hk]; simp only [Option.getD_some]; rw [hj]; rfl

theorem sig_kernel (v w : S.Label) (hcov : B.Covered v w) :
    B.Kernel (B.sig v w) (fun p => v p + w p) := by
  refine ⟨fun p => S.mem_diff_iff' v w p, fun i => ?_⟩
  obtain ⟨k, hk, -⟩ := hcov i
  have : B.firstForm v w i = (B.forms i (S.localDiff v w i).card).findIdx?
      (fun ℓ => decide (∀ p ∈ S.localDiff v w i, dot (ℓ p) ((fun p => v p + w p) p) = 1)) := rfl
  rw [hk] at this
  change _ = some ((B.firstForm v w i).getD 0)
  rw [hk]; exact this.symm

theorem sig_common_right (v w : S.Label) : ∀ p ∉ (B.sig v w).D, w p = (B.sig v w).common p := by
  intro p hp
  simp [Banks.sig] at hp ⊢; simp [hp]
  simpa [diff, eq_comm] using hp

theorem mem_keyList (σ : S.Key) (hσ : σ ∈ S.keyList B) :
    ∃ v w : S.Label, Odd (S.diff v w).card ∧ B.Covered v w ∧ B.sig v w = σ := by
  classical
  unfold keyList at hσ
  rw [List.mem_dedup, List.mem_map] at hσ
  obtain ⟨⟨v, w⟩, hvw, rfl⟩ := hσ
  unfold freePairs at hvw
  rw [List.mem_filter] at hvw
  have := of_decide_eq_true hvw.2
  exact ⟨v, w, this.1, this.2, rfl⟩

/-- A realized key has a source, a destination and a kernel hit. -/
theorem keyList_spec (σ : S.Key) (hσ : σ ∈ S.keyList B) :
    ∃ v₀ w₀ : S.Label, B.Src σ v₀ ∧ B.Kernel σ (fun p => v₀ p + w₀ p) ∧ B.Dst σ w₀ := by
  obtain ⟨v, w, -, hcov, rfl⟩ := mem_keyList B σ hσ
  exact ⟨v, w, sig_src B v w hcov, sig_kernel B v w hcov,
    B.dst_of_src _ v w (sig_src B v w hcov) (sig_kernel B v w hcov) (sig_common_right B v w)⟩

/-! ## Colours of a key -/

theorem colour_key (σ : S.Key) (i : Fin S.d) (p : Fin S.L) (hp : S.blk p = i.val) (y : S.Letter p) :
    (B.keyColouring σ).colour p y = dot (B.keyForm σ i p) y + B.keyFlip σ i p := by
  have : (⟨S.blk p, S.blk_lt p⟩ : Fin S.d) = i := Fin.ext hp
  rw [← this]; rfl

theorem not_blue_iff (σ : S.Key) (s : S.Sym) :
    ¬ S.blueOf B σ s ↔ (B.keyColouring σ).colour s.1 s.2 = 0 := by
  unfold blueOf
  rcases bit_cases ((B.keyColouring σ).colour s.1 s.2) with h | h <;> simp [h]

theorem mem_local (σ : S.Key) (i : ℕ) (p : Fin S.L) :
    p ∈ σ.local i ↔ p ∈ σ.D ∧ S.blk p = i := by
  simp [Key.local, block]

/-! ## Realized keys -/

theorem keyList_valid (σ : S.Key) (hσ : σ ∈ S.keyList B) : σ.Valid := by
  obtain ⟨v, w, hodd, -, rfl⟩ := mem_keyList B σ hσ
  exact ⟨hodd, fun p hp => by simp [Banks.sig] at hp ⊢; simp [hp]⟩

/-- A source of a realized key is red on `D`. -/
theorem src_red (σ : S.Key) (v : S.Label) (hs : B.Src σ v) (p : Fin S.L) (hp : p ∈ σ.D) :
    ¬ S.blueOf B σ ⟨p, v p⟩ := by
  let i : Fin S.d := ⟨S.blk p, S.blk_lt p⟩
  have hpl : p ∈ σ.local i := (S.mem_local σ i p).mpr ⟨hp, rfl⟩
  have hadm := of_decide_eq_true (getD_of_findIdx? (0 : Fin S.L → F) (hs.2 i))
  have h0 := hadm.1 p hpl
  rw [not_blue_iff, colour_key B σ i p rfl]
  exact h0

/-- A realized key has, on every position of `D`, a red and a blue letter. -/
theorem keyList_letters (σ : S.Key) (hσ : σ ∈ S.keyList B) (p : Fin S.L) (hp : p ∈ σ.D) :
    (∃ y, S.blueOf B σ ⟨p, y⟩) ∧ (∃ y, ¬ S.blueOf B σ ⟨p, y⟩) := by
  obtain ⟨v₀, w₀, hs, -, hd⟩ := keyList_spec B σ hσ
  exact ⟨⟨w₀ p, hd.2 p hp⟩, ⟨v₀ p, src_red B σ v₀ hs p hp⟩⟩

/-- Inside a realized rectangle, a red label agreeing with the common letters is a source. -/
theorem keyList_src (σ : S.Key) (hσ : σ ∈ S.keyList B) (v : S.Label)
    (hc : ∀ p ∉ σ.D, v p = σ.common p) (hred : ∀ p ∈ σ.D, ¬ S.blueOf B σ ⟨p, v p⟩) :
    B.Src σ v := by
  obtain ⟨v₀, w₀, hs₀, -, -⟩ := keyList_spec B σ hσ
  refine ⟨hc, fun i => ?_⟩
  rw [← hs₀.2 i]
  unfold Banks.firstFlip
  congr 1
  funext φ
  rw [decide_eq_decide]
  have hcol : ∀ p ∈ S.block i, Colouring.colour ⟨B.keyForm σ i, φ⟩ p (v p) =
      Colouring.colour ⟨B.keyForm σ i, φ⟩ p (v₀ p) := by
    intro p hpb
    have hpi : S.blk p = i.val := by simpa [block] using hpb
    by_cases hp : p ∈ σ.D
    · have hr := hred p hp
      have hr₀ := src_red B σ v₀ hs₀ p hp
      rw [not_blue_iff, colour_key B σ i p hpi] at hr hr₀
      change dot (B.keyForm σ i p) (v p) + φ p = dot (B.keyForm σ i p) (v₀ p) + φ p
      simp only at hr hr₀
      generalize dot (B.keyForm σ i p) (v p) = a at *
      generalize dot (B.keyForm σ i p) (v₀ p) = b at *
      generalize B.keyFlip σ i p = c at *
      generalize φ p = e
      revert hr hr₀; revert a b c e; decide
    · rw [hc p hp, hs₀.1 p hp]
  unfold Admissible
  have e2 : ((S.block i \ σ.local i).filter fun p =>
      Colouring.colour ⟨B.keyForm σ i, φ⟩ p (v p) = 0) =
      ((S.block i \ σ.local i).filter fun p =>
      Colouring.colour ⟨B.keyForm σ i, φ⟩ p (v₀ p) = 0) :=
    Finset.filter_congr fun p hp => by rw [hcol p (Finset.mem_sdiff.mp hp).1]
  rw [e2]
  refine and_congr_left' (forall₂_congr fun p hp => ?_)
  rw [hcol p (Finset.mem_inter.mp hp).2]

/-- Under the kernel, a blue destination forces a red source. -/
theorem kernel_red (σ : S.Key) (v w : S.Label) (hk : B.Kernel σ (fun p => v p + w p))
    (hw : ∀ p ∈ σ.D, S.blueOf B σ ⟨p, w p⟩) (p : Fin S.L) (hp : p ∈ σ.D) :
    ¬ S.blueOf B σ ⟨p, v p⟩ := by
  let i : Fin S.d := ⟨S.blk p, S.blk_lt p⟩
  have hpl : p ∈ σ.local i := (S.mem_local σ i p).mpr ⟨hp, rfl⟩
  have hsep := of_decide_eq_true (getD_of_findIdx? (0 : ∀ p : Fin S.L, S.Letter p) (hk.2 i))
  have h1 := hsep p hpl
  change dot (B.keyForm σ i p) (v p + w p) = 1 at h1
  have h2 := hw p hp
  unfold blueOf at h2 ⊢
  rw [colour_key B σ i p rfl] at h2 ⊢
  simp only at h2 ⊢
  rw [dot_add_right] at h1
  generalize dot (B.keyForm σ i p) (v p) = a at *
  generalize dot (B.keyForm σ i p) (w p) = b at *
  generalize B.keyFlip σ i p = c at *
  revert h1 h2; revert a b c; decide

/-! ## Tree leaves -/

theorem mem_level_range (ok : ℕ → BState → S.Label → Bool) (v : S.Label) (hv : v ∈ S.labels)
    (f : ℕ → BState) : ∀ n, (∀ j < n, f j ∈ S.states B j ∧ ok j (f j) v = true) →
      (v, (List.range n).map f) ∈ S.level B ok n
  | 0, _ => by
      simp only [level, List.range_zero, List.map_nil, List.mem_map]
      exact ⟨v, hv, rfl⟩
  | n+1, h => by
      rw [level, List.mem_flatMap]
      refine ⟨(v, (List.range n).map f), mem_level_range ok v hv f n (fun j hj => h j (by omega)), ?_⟩
      rw [List.mem_map]
      refine ⟨f n, List.mem_filter.mpr ⟨(h n (by omega)).1, (h n (by omega)).2⟩, ?_⟩
      simp [List.range_succ]

theorem keyStates_eq (σ : S.Key) : S.keyStates σ = (List.range S.d).map (fun j =>
    if h : j < S.d then ((σ.local j).card, σ.form ⟨j, h⟩, σ.flip ⟨j, h⟩) else (0, 0, 0)) := by
  apply List.ext_getElem
  · simp [keyStates]
  · intro n h1 h2
    have hn : n < S.d := by simpa [keyStates] using h1
    simp [keyStates, hn]

theorem keyState_mem (σ : S.Key) (i : Fin S.d)
    (hf : σ.form i < (B.forms i (σ.local i).card).length)
    (hφ : σ.flip i < (B.flips i (σ.local i).card).length) :
    ((σ.local i).card, σ.form i, σ.flip i) ∈ S.states B i := by
  unfold states
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  have hsub : σ.local i ⊆ S.block i := Finset.inter_subset_right
  exact ⟨_, Nat.lt_succ_of_le (Finset.card_le_card hsub), _, hf, _, hφ, rfl⟩

theorem card_filter_split (T D : Finset (Fin S.L)) (P : Fin S.L → Prop) [DecidablePred P]
    (hD : D ⊆ T) (hP : ∀ p ∈ D, P p) :
    (T.filter P).card = D.card + ((T \ D).filter P).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    by_cases hp : p ∈ D
    · simp [hp, hD hp, hP p hp]
    · simp [hp]
  · rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp').1).2 hp

theorem card_filter_off (T D : Finset (Fin S.L)) (P : Fin S.L → Prop) [DecidablePred P]
    (hP : ∀ p ∈ D, ¬ P p) :
    (T.filter P).card = ((T \ D).filter P).card := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  by_cases hp : p ∈ D
  · simp [hp, hP p hp]
  · simp [hp]

/-- Sources of realized keys have ingress leaves. -/
theorem src_leaf (hall : ∀ v : S.Label, v ∈ S.labels) (σ : S.Key) (hσ : σ ∈ S.keyList B)
    (v : S.Label) (hs : B.Src σ v) :
    (v, S.keyStates σ) ∈ S.level B (srcOK S B) S.d := by
  obtain ⟨v₀, w₀, -, hk, -⟩ := keyList_spec B σ hσ
  rw [keyStates_eq]
  apply mem_level_range B _ v (hall v)
  intro j hj
  simp only [dif_pos hj]
  let i : Fin S.d := ⟨j, hj⟩
  change ((σ.local i).card, σ.form i, σ.flip i) ∈ S.states B i ∧
    srcOK S B i ((σ.local i).card, σ.form i, σ.flip i) v = true
  refine ⟨keyState_mem B σ i (lt_of_findIdx? (hk.2 i)) (lt_of_findIdx? (hs.2 i)), ?_⟩
  have hadm : S.Admissible i (B.keyForm σ i) (B.keyFlip σ i) (σ.local i) v :=
    of_decide_eq_true (getD_of_findIdx? (0 : Fin S.L → F) (hs.2 i))
  unfold srcOK redCount
  rw [beq_iff_eq]
  change ((S.block i).filter fun p =>
    Colouring.colour ⟨B.keyForm σ i, B.keyFlip σ i⟩ p (v p) = 0).card = _
  rw [card_filter_split _ (σ.local i) _ Finset.inter_subset_right hadm.1]
  exact congrArg _ hadm.2

/-- Destinations of realized keys have egress leaves. -/
theorem dst_leaf (hall : ∀ v : S.Label, v ∈ S.labels) (σ : S.Key) (hσ : σ ∈ S.keyList B)
    (w : S.Label) (hd : B.Dst σ w) :
    (w, S.keyStates σ) ∈ S.level B (dstOK S B) S.d := by
  obtain ⟨v₀, w₀, hs, hk, -⟩ := keyList_spec B σ hσ
  rw [keyStates_eq]
  apply mem_level_range B _ w (hall w)
  intro j hj
  simp only [dif_pos hj]
  let i : Fin S.d := ⟨j, hj⟩
  change ((σ.local i).card, σ.form i, σ.flip i) ∈ S.states B i ∧
    dstOK S B i ((σ.local i).card, σ.form i, σ.flip i) w = true
  refine ⟨keyState_mem B σ i (lt_of_findIdx? (hk.2 i)) (lt_of_findIdx? (hs.2 i)), ?_⟩
  have hadm : S.Admissible i (B.keyForm σ i) (B.keyFlip σ i) (σ.local i) v₀ :=
    of_decide_eq_true (getD_of_findIdx? (0 : Fin S.L → F) (hs.2 i))
  unfold dstOK redCount
  rw [beq_iff_eq]
  change ((S.block i).filter fun p =>
    Colouring.colour ⟨B.keyForm σ i, B.keyFlip σ i⟩ p (w p) = 0).card = _
  rw [card_filter_off _ (σ.local i) _ (fun p hp => ?_)]
  · rw [← hadm.2]
    congr 1
    refine Finset.filter_congr fun p hp => ?_
    have hp' : p ∉ σ.D := fun h => (Finset.mem_sdiff.mp hp).2
      ((S.mem_local σ i p).mpr ⟨h, by simpa [block] using (Finset.mem_sdiff.mp hp).1⟩)
    rw [hd.1 p hp', hs.1 p hp']
  · obtain ⟨hpD, hpi⟩ := (S.mem_local σ i p).mp hp
    have := hd.2 p hpD
    rw [colour_key B σ i p hpi] at this
    change dot (B.keyForm σ i p) (w p) + B.keyFlip σ i p ≠ 0
    rw [this]; decide

/-- A nonzero free mask names a realized key. -/
theorem freeMask_key (hall : ∀ v : S.Label, v ∈ S.labels) (σ : S.Key) (v w : S.Label)
    (h : B.freeMask σ v w ≠ 0) : σ ∈ S.keyList B := by
  classical
  unfold Banks.freeMask at h
  split_ifs at h with hc
  · obtain ⟨hodd, hcov, rfl⟩ := hc
    unfold keyList
    rw [List.mem_dedup, List.mem_map]
    refine ⟨(v, w), ?_, rfl⟩
    unfold freePairs
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true ⟨hodd, hcov⟩⟩
    unfold pairList
    rw [List.mem_flatMap]
    exact ⟨v, hall v, List.mem_map.mpr ⟨w, hall w, rfl⟩⟩
  · exact absurd rfl h

/-! ## Coset labels of realized keys -/

/-- A realized key's form is nonzero on `D`. -/
theorem form_ne_zero (σ : S.Key) (hσ : σ ∈ S.keyList B) (p : Fin S.L) (hp : p ∈ σ.D) :
    (B.keyColouring σ).form p ≠ 0 := by
  obtain ⟨v₀, w₀, -, hk, -⟩ := keyList_spec B σ hσ
  let i : Fin S.d := ⟨S.blk p, S.blk_lt p⟩
  have hpl : p ∈ σ.local i := (S.mem_local σ i p).mpr ⟨hp, rfl⟩
  have hsep := of_decide_eq_true (getD_of_findIdx? (0 : ∀ p : Fin S.L, S.Letter p) (hk.2 i))
  have h1 := hsep p hpl
  intro h0
  change dot ((B.keyColouring σ).form p) _ = 1 at h1
  rw [h0, dot_zero_left] at h1
  exact zero_ne_one h1

theorem cosetLabel_common (σ : S.Key) (c : F) (x : RectangleAction.Local (S.ell σ)) (p : Fin S.L)
    (hp : p ∉ σ.D) : S.cosetLabel B σ c x p = σ.common p := by
  simp [cosetLabel, hp]

theorem colour_cosetLabel (σ : S.Key) (hσ : σ ∈ S.keyList B) (c : F)
    (x : RectangleAction.Local (S.ell σ)) (p : Fin S.L) (hp : p ∈ σ.D) :
    (B.keyColouring σ).colour p (S.cosetLabel B σ c x p) = c := by
  simp only [cosetLabel, if_pos hp, Colouring.colour]
  rw [Coset.dot_ins _ (form_ne_zero B σ hσ p hp)]
  generalize (B.keyColouring σ).flip p = φ
  revert c φ; decide

theorem localOf_cosetLabel (σ : S.Key) (c : F) (x : RectangleAction.Local (S.ell σ)) :
    S.localOf B σ (S.cosetLabel B σ c x) = x := by
  unfold localOf
  rw [S.toLocal_congr σ _ (S.part σ x) fun p hp => by
    simp only [cosetLabel, if_pos hp, keyPivot]; exact Coset.drop_ins _ _ _]
  exact S.toLocal_part σ x

theorem cosetLabel_injective (σ : S.Key) (c : F) : Function.Injective (S.cosetLabel B σ c) :=
  fun x y h => by rw [← S.localOf_cosetLabel B σ c x, h, S.localOf_cosetLabel]

theorem cosetLabel_localOf (σ : S.Key) (hσ : σ ∈ S.keyList B) (c : F) (w : S.Label)
    (hw : ∀ p ∉ σ.D, w p = σ.common p) (hc : ∀ p ∈ σ.D, (B.keyColouring σ).colour p (w p) = c) :
    S.cosetLabel B σ c (S.localOf B σ w) = w := by
  funext p
  by_cases hp : p ∈ σ.D
  · simp only [cosetLabel, if_pos hp, localOf]
    rw [S.part_toLocal σ _ p hp]
    apply Coset.ins_drop _ (form_ne_zero B σ hσ p hp)
    have := hc p hp
    unfold Colouring.colour at this
    rw [← this]
    generalize dot ((B.keyColouring σ).form p) (w p) = a
    generalize (B.keyColouring σ).flip p = φ
    revert a φ; decide
  · rw [S.cosetLabel_common B σ c _ p hp, hw p hp]

/-- The XOR of a red source and a blue destination is the difference label. -/
theorem cosetLabel_add (σ : S.Key) (x y : RectangleAction.Local (S.ell σ)) :
    (fun p => S.srcLabel B σ x p + S.dstLabel B σ y p) = S.diffLabel B σ (x + y) := by
  funext p
  unfold srcLabel dstLabel diffLabel cosetLabel
  by_cases hp : p ∈ σ.D
  · simp only [if_pos hp]
    rw [Coset.ins_add, S.part_add]
    congr 1
    generalize (B.keyColouring σ).flip p = φ
    revert φ; decide
  · simp only [if_neg hp]
    exact binary_cancel _

theorem srcLabel_src (σ : S.Key) (hσ : σ ∈ S.keyList B) (x : RectangleAction.Local (S.ell σ)) :
    B.Src σ (S.srcLabel B σ x) :=
  keyList_src B σ hσ _ (fun p hp => S.cosetLabel_common B σ 0 x p hp)
    (fun p hp => (not_blue_iff B σ _).mpr (colour_cosetLabel B σ hσ 0 x p hp))

theorem dstLabel_dst (σ : S.Key) (hσ : σ ∈ S.keyList B) (x : RectangleAction.Local (S.ell σ)) :
    B.Dst σ (S.dstLabel B σ x) :=
  ⟨fun p hp => S.cosetLabel_common B σ 1 x p hp, fun p hp => colour_cosetLabel B σ hσ 1 x p hp⟩

/-- The red labels of a realized rectangle are exactly its source coset labels. -/
theorem srcLabel_localOf (σ : S.Key) (hσ : σ ∈ S.keyList B) (v : S.Label) (hs : B.Src σ v) :
    S.srcLabel B σ (S.localOf B σ v) = v :=
  S.cosetLabel_localOf B σ hσ 0 v hs.1 fun p hp =>
    (not_blue_iff B σ ⟨p, v p⟩).mp (src_red B σ v hs p hp)

theorem dstLabel_localOf (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (hd : B.Dst σ w) :
    S.dstLabel B σ (S.localOf B σ w) = w :=
  S.cosetLabel_localOf B σ hσ 1 w hd.1 hd.2

theorem keyList_nodup : (S.keyList B).Nodup := List.nodup_dedup _

end
end Multiscale.Shape


