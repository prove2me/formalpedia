-- Prove2me | Definitions.hex_2b.hex_dc.Def_DSubmissionMultiscaleCountingLabels
-- name    : DSubmissionMultiscaleCountingLabels
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:02:08.602247+00:00
-- url     : https://prove2.me/theorems/2bdc2bae-29e2-5891-abfe-1f2e479f1434
-- title:
--   D module Submission.Multiscale.CountingLabels
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_52.hex_97.Def_DSubmissionMultiscaleBank
import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscaleBoundaryOK
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Label-layer counting for the multiscale weight bound

* `tree_axes_le`: a block-`i` tree node flags only the out-slots of block `i`, in both
  halves, so its axes number at most `2 Σ_{p ∈ block i} (2^{r p} - 1)`. -/

namespace Multiscale.CountingLabels
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.Shape (BState flags flag)

section Axes
variable (S : Shape) (B : S.Banks) (m : ℕ)

/-- Out-slots of block `i`, as auxiliary slots. -/
noncomputable def outOfBlock (i : ℕ) : Finset S.Aux :=
  (univ.filter fun o : S.OutSlot => S.blk o.1 = i).map ⟨Sum.inl, Sum.inl_injective⟩

theorem card_outOfBlock (i : ℕ) :
    (outOfBlock S i).card = ∑ p ∈ S.block i, (2 ^ S.r p - 1) := by
  unfold outOfBlock
  rw [card_map, card_filter, Fintype.sum_sigma, Shape.block, sum_filter]
  apply sum_congr rfl
  intro p _
  split_ifs with h
  · rw [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, S.card_letter]
  · simp

theorem tree_axes_le (want : F) (i : ℕ) (c : BState) (v : S.Label) :
    (AdaptiveDFT.LinearBundleRAM.axes (flags S B m want i c v)).card ≤
      2 * ∑ p ∈ S.block i, (2 ^ S.r p - 1) := by
  classical
  set H := S.H m with hH
  have hH' : H = m + S.auxDim := rfl
  set T : Finset ℕ := (outOfBlock S i).image fun x => (S.auxIndex x).val
  have hT : T.card ≤ ∑ p ∈ S.block i, (2 ^ S.r p - 1) :=
    card_image_le.trans (card_outOfBlock S i).le
  have hmaps : ∀ q ∈ AdaptiveDFT.LinearBundleRAM.axes (flags S B m want i c v),
      (decide (q < H), q % H - m) ∈ (univ : Finset Bool) ×ˢ T ∧ m ≤ q % H ∧ q < 2 * H := by
    intro q hq
    unfold AdaptiveDFT.LinearBundleRAM.axes flags at hq
    rw [mem_filter, Tape.len_tab, mem_range] at hq
    obtain ⟨hq1, hq2⟩ := hq
    rw [Tape.look_tab, if_pos hq1] at hq2
    unfold flag at hq2
    simp only at hq2
    by_cases hc : m ≤ q % S.H m ∧ q % S.H m < m + S.auxDim
    · rw [dif_pos hc] at hq2
      refine ⟨?_, hc.1, hq1⟩
      rw [mem_product]
      refine ⟨mem_univ _, ?_⟩
      generalize hx : S.auxIndex.symm ⟨q % S.H m - m, by omega⟩ = x at hq2
      rcases x with ⟨p, y⟩ | z
      · simp only at hq2
        have hb : S.blk p = i := by
          by_contra hb; exact hq2 (by simp [hb])
        refine mem_image.mpr ⟨.inl ⟨p, y⟩, ?_, ?_⟩
        · unfold outOfBlock; simp [hb]
        · rw [← hx]; simp [hH]
      · exact absurd rfl hq2
    · rw [dif_neg hc] at hq2; exact absurd rfl hq2
  have hinj : Set.InjOn (fun q => (decide (q < H), q % H - m))
      (AdaptiveDFT.LinearBundleRAM.axes (flags S B m want i c v) : Set ℕ) := by
    intro q hq q' hq' he
    obtain ⟨-, hm1, hl1⟩ := hmaps q hq
    obtain ⟨-, hm2, hl2⟩ := hmaps q' hq'
    simp only [Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨h1, h2⟩ := he
    have hmod : q % H = q' % H := by omega
    have hp : 0 < H := by omega
    rcases Nat.lt_or_ge q H with ha | ha
    · have hb : q' < H := h1.mp ha
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; exact hmod
    · have hb : ¬ q' < H := fun hb => absurd (h1.mpr hb) (by omega)
      rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  calc _ ≤ ((univ : Finset Bool) ×ˢ T).card :=
        card_le_card_of_injOn _ (fun q hq => (hmaps q hq).1) hinj
    _ = 2 * T.card := by rw [card_product, card_univ, Fintype.card_bool]
    _ ≤ _ := Nat.mul_le_mul_left _ hT

end Axes

/-! ## Charged groups -/

section Charged
variable (S : Shape)

theorem card_vanish (J : Finset (Fin S.L)) :
    (univ.filter fun a : S.Label => ∀ p ∉ J, a p = 0).card = 2 ^ ∑ p ∈ J, S.r p := by
  classical
  have hset : (univ.filter fun a : S.Label => ∀ p ∉ J, a p = 0) =
      Fintype.piFinset fun p => if p ∈ J then (univ : Finset (S.Letter p)) else {0} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h p
      split_ifs with hp
      · exact mem_univ _
      · exact mem_singleton.mpr (h p hp)
    · intro h p hp
      have := h p
      rw [if_neg hp] at this
      exact mem_singleton.mp this
  rw [hset, Fintype.card_piFinset]
  rw [← prod_pow_eq_pow_sum]
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun p => p ∈ J)]
  have h1 : ∏ p ∈ univ.filter (fun p => p ∈ J),
      (if p ∈ J then (univ : Finset (S.Letter p)) else {0}).card = ∏ p ∈ J, 2 ^ S.r p := by
    rw [filter_mem_eq_inter, univ_inter]
    apply prod_congr rfl
    intro p hp
    rw [if_pos hp, card_univ, S.card_letter]
  have h2 : ∏ p ∈ univ.filter (fun p => p ∉ J),
      (if p ∈ J then (univ : Finset (S.Letter p)) else {0}).card = 1 := by
    apply prod_eq_one
    intro p hp
    rw [mem_filter] at hp
    rw [if_neg hp.2, card_singleton]
  rw [h1, h2, mul_one]

/-- Sharp group count: `|chargedGroups| ≤ 2^L · 2^(labelBits/2)`. -/
theorem chargedGroups_length_sharp :
    (S.chargedGroups).length ≤ 2 ^ S.L * 2 ^ (S.labelBits / 2) := by
  classical
  unfold Shape.chargedGroups
  refine (InputsWidth.flatMap_length_le _ _ (2 ^ (S.labelBits / 2)) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro J hJ
    rw [List.length_map, Enum.length_filter_of_complete _ S.labels_nodup_of_code
      S.mem_labels_of_code]
    have hc : (univ.filter fun x : S.Label => decide (∀ p ∉ J, x p = 0) = true) =
        univ.filter fun a : S.Label => ∀ p ∉ J, a p = 0 := by
      apply filter_congr; intro x _; simp
    rw [hc, card_vanish]
    apply Nat.pow_le_pow_right (by norm_num)
    unfold Shape.chargedSets at hJ
    have hJ' := (List.mem_filter.mp hJ).2
    have hne : ChargedMask.coeff S.r S.p₀ J ≠ 0 := by simpa using hJ'
    have := ChargedMask.coeff_support S.r S.p₀ J hne
    unfold ChargedMask.omega at this
    have hlb : ∑ p : Fin S.L, S.r p = S.labelBits := rfl
    rw [show (∑ p ∈ (univ : Finset (Fin S.L)), S.r p) = S.labelBits from hlb] at this
    omega
  · unfold Shape.chargedSets
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_map, List.length_range]

end Charged

/-! ## Tree level sizes: generic counting -/

section Levels
variable (S : Shape) (B : S.Banks)

theorem sum_map_flatMap {α β : Type*} (l : List α) (h : α → List β) (G : β → ℕ) :
    ((l.flatMap h).map G).sum = (l.map fun x => ((h x).map G).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

theorem sum_map_const' {β : Type*} (l : List β) (a : ℕ) : (l.map fun _ => a).sum = l.length * a := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- Number of states of block `j` that `ok` admits for `v`. -/
def cnt (ok : ℕ → BState → S.Label → Bool) (j : ℕ) (v : S.Label) : ℕ :=
  ((Shape.states S B j).filter fun c => ok j c v).length

theorem level_map_sum (ok : ℕ → BState → S.Label → Bool) (g : S.Label → ℕ) (n : ℕ) :
    ((S.level B ok n).map fun x => g x.1).sum =
      (S.labels.map fun v => (∏ j ∈ range n, cnt S B ok j v) * g v).sum := by
  induction n generalizing g with
  | zero =>
    simp only [Shape.level, List.map_map, prod_range_zero, one_mul]
    rfl
  | succ n ih =>
    rw [Shape.level, sum_map_flatMap]
    have : ∀ x : S.Node, ((((Shape.states S B n).filter fun c => ok n c x.1).map
        fun c => (x.1, x.2 ++ [c])).map fun y => g y.1).sum = cnt S B ok n x.1 * g x.1 := by
      intro x
      rw [List.map_map, show ((fun y : S.Node => g y.1) ∘ fun c => (x.1, x.2 ++ [c])) =
        fun _ => g x.1 from rfl]
      exact sum_map_const' _ _
    simp only [this]
    rw [ih (fun v => cnt S B ok n v * g v)]
    congr 1
    apply List.map_congr_left
    intro v _
    rw [prod_range_succ]; ring

theorem labels_sum (F : S.Label → ℕ) : (S.labels.map F).sum = ∑ v, F v := by
  classical
  rw [← List.sum_toFinset F S.labels_nodup_of_code]
  congr 1
  ext v; simp [S.mem_labels_of_code v]

theorem level_length_eq (ok : ℕ → BState → S.Label → Bool) (n : ℕ) :
    (S.level B ok n).length = ∑ v, ∏ j ∈ range n, cnt S B ok j v := by
  have h := level_map_sum S B ok (fun _ => 1) n
  rw [sum_map_const', mul_one] at h
  rw [h, ← labels_sum]
  simp

/-- Independence of disjoint blocks on the product label set. -/
theorem indep (n : ℕ) (F G : S.Label → ℕ)
    (hF : ∀ v w : S.Label, (∀ p, S.blk p ≠ n → v p = w p) → F v = F w)
    (hG : ∀ v w : S.Label, (∀ p, S.blk p = n → v p = w p) → G v = G w) :
    (∑ v, F v * G v) * Fintype.card S.Label = (∑ v, F v) * (∑ v, G v) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun p : Fin S.L => S.blk p = n) (fun p => S.Letter p)
  let x0 : ∀ p : {p : Fin S.L // S.blk p = n}, S.Letter p := fun _ => 0
  let y0 : ∀ p : {p : Fin S.L // ¬ S.blk p = n}, S.Letter p := fun _ => 0
  have hFe : ∀ x y, F (e.symm (x, y)) = F (e.symm (x0, y)) := by
    intro x y; apply hF; intro p hp
    simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg hp]
  have hGe : ∀ x y, G (e.symm (x, y)) = G (e.symm (x, y0)) := by
    intro x y; apply hG; intro p hp
    simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hp]
  have hsum : ∀ φ : S.Label → ℕ, ∑ v, φ v = ∑ x, ∑ y, φ (e.symm (x, y)) := by
    intro φ
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm φ]
  have hcard : Fintype.card S.Label =
      Fintype.card (∀ p : {p : Fin S.L // S.blk p = n}, S.Letter p) *
        Fintype.card (∀ p : {p : Fin S.L // ¬ S.blk p = n}, S.Letter p) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [hsum (fun v => F v * G v), hsum F, hsum G, hcard]
  simp only [hFe, hGe]
  simp only [sum_const, card_univ, smul_eq_mul]
  have : ∑ x, ∑ y, F (e.symm (x0, y)) * G (e.symm (x, y0)) =
      (∑ y, F (e.symm (x0, y))) * ∑ x, G (e.symm (x, y0)) := by
    rw [sum_mul_sum]; exact sum_comm
  rw [this, ← Finset.mul_sum]
  ring

theorem prod_indep (c : ℕ → S.Label → ℕ)
    (hc : ∀ j (v w : S.Label), (∀ p, S.blk p = j → v p = w p) → c j v = c j w) (n : ℕ) :
    (∑ v, ∏ j ∈ range n, c j v) * Fintype.card S.Label ^ n =
      Fintype.card S.Label * ∏ j ∈ range n, ∑ v, c j v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI := indep S n (fun v => ∏ j ∈ range n, c j v) (c n)
      (fun v w h => prod_congr rfl fun j hj => hc j v w fun p hp =>
        h p (by have := mem_range.mp hj; omega))
      (hc n)
    simp only [prod_range_succ]
    calc (∑ v, (∏ j ∈ range n, c j v) * c n v) * Fintype.card S.Label ^ (n + 1)
        = ((∑ v, (∏ j ∈ range n, c j v) * c n v) * Fintype.card S.Label) *
            Fintype.card S.Label ^ n := by ring
      _ = (∑ v, ∏ j ∈ range n, c j v) * Fintype.card S.Label ^ n * ∑ v, c n v := by rw [hI]; ring
      _ = _ := by rw [ih]; ring

theorem card_label : Fintype.card S.Label = 2 ^ S.labelBits := by
  rw [Fintype.card_pi]
  simp only [S.card_letter]
  rw [prod_pow_eq_pow_sum]; rfl

/-- Exactly half of the letters have colour zero under a nonzero form. -/
theorem card_colour_zero {r : ℕ} (ℓ : Space (Fin r)) (hℓ : ℓ ≠ 0) (φ : F) :
    2 * (univ.filter fun y : Space (Fin r) => dot ℓ y + φ = 0).card = 2 ^ r := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, ℓ j ≠ 0 := by
    by_contra h; push Not at h; exact hℓ (funext h)
  have hj1 : ℓ j = 1 := by revert hj; generalize ℓ j = x; revert x; decide
  have hflip : ∀ x : F, x + 1 + φ = 0 ↔ ¬ (x + φ = 0) := by revert φ; decide
  have hbij : (univ.filter fun y : Space (Fin r) => dot ℓ y + φ = 0).card =
      (univ.filter fun y : Space (Fin r) => ¬ (dot ℓ y + φ = 0)).card := by
    apply card_nbij' (· + eu j) (· + eu j)
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      rw [dot_add_right, dot_eu_right, hj1, hflip]; exact not_not.mpr hy
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      rw [dot_add_right, dot_eu_right, hj1, hflip]; exact hy
    · intro y _; simp only; rw [add_assoc, binary_cancel, add_zero]
    · intro y _; simp only; rw [add_assoc, binary_cancel, add_zero]
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Space (Fin r))))
    (fun y => dot ℓ y + φ = 0)
  have hcu : (univ : Finset (Space (Fin r))).card = 2 ^ r := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  omega

/-- Labels with a prescribed number of red positions in `T`. -/
theorem red_labels (T : Finset (Fin S.L)) (col : ∀ p, S.Letter p → F)
    (hbal : ∀ p ∈ T, 2 * (univ.filter fun y => col p y = 0).card = 2 ^ S.r p) (u : ℕ) :
    (univ.filter fun v : S.Label => (T.filter fun p => col p (v p) = 0).card = u).card * 2 ^ T.card =
      T.card.choose u * Fintype.card S.Label := by
  classical
  set Rf : S.Label → Finset (Fin S.L) := fun v => T.filter fun p => col p (v p) = 0
  rw [card_eq_sum_card_fiberwise (f := Rf) (t := powersetCard u T)
    (by intro v hv
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv
        exact Finset.mem_coe.mpr (mem_powersetCard.mpr ⟨filter_subset _ _, hv⟩))]
  have hfib : ∀ R0 ∈ powersetCard u T,
      ((univ.filter fun v : S.Label => (Rf v).card = u).filter fun v => Rf v = R0).card * 2 ^ T.card =
        Fintype.card S.Label := by
    intro R0 hR0
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hR0
    have hset : ((univ.filter fun v : S.Label => (Rf v).card = u).filter fun v => Rf v = R0) =
        Fintype.piFinset fun p => if p ∈ T then univ.filter (fun y => (col p y = 0 ↔ p ∈ R0))
          else univ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h⟩ p
        split_ifs with hp
        · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          rw [← h]; simp [Rf, hp]
        · exact mem_univ _
      · intro h
        have hRv : Rf v = R0 := by
          ext p
          simp only [Rf, mem_filter]
          constructor
          · rintro ⟨hp, hc⟩
            have := h p; rw [if_pos hp, mem_filter] at this
            exact this.2.mp hc
          · intro hp
            have hpT := hsub hp
            have := h p; rw [if_pos hpT, mem_filter] at this
            exact ⟨hpT, this.2.mpr hp⟩
        exact ⟨by rw [hRv, hcard], hRv⟩
    rw [hset, Fintype.card_piFinset, Fintype.card_pi]
    simp only [S.card_letter]
    have h2T : (2 : ℕ) ^ T.card = ∏ p, (if p ∈ T then 2 else 1) := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [h2T, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    split_ifs with hp
    · by_cases hpR : p ∈ R0
      · simp only [hpR, iff_true]
        rw [mul_comm]; exact hbal p hp
      · simp only [hpR, iff_false]
        have htot := card_filter_add_card_filter_not (s := (univ : Finset (S.Letter p)))
          (fun y => col p y = 0)
        rw [card_univ, S.card_letter] at htot
        have := hbal p hp
        omega
    · rw [card_univ, S.card_letter, mul_one]
  rw [sum_mul, sum_congr rfl hfib, sum_const, card_powersetCard, smul_eq_mul]

theorem length_filter_eq_sum {α : Type*} (l : List α) (q : α → Bool) :
    (l.filter q).length = (l.map fun c => if q c then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split_ifs with h <;> simp [ih, h] <;> ring

theorem sum_list_comm {α ι : Type*} [Fintype ι] (l : List α) (h : ι → α → ℕ) :
    ∑ v, (l.map (h v)).sum = (l.map fun c => ∑ v, h v c).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem list_range_sum (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem states_sum (j : ℕ) (h : BState → ℕ) :
    ((Shape.states S B j).map h).sum =
      ∑ s ∈ range (S.size j + 1), ∑ k ∈ range (B.forms j s).length,
        ∑ φ ∈ range (B.flips j s).length, h (s, k, φ) := by
  unfold Shape.states
  rw [sum_map_flatMap, list_range_sum]
  apply sum_congr rfl; intro s _
  rw [sum_map_flatMap, list_range_sum]
  apply sum_congr rfl; intro k _
  rw [List.map_map, list_range_sum]
  rfl

/-- The red count of one block state over all labels. -/
theorem sum_cnt (hB : ∀ i s, ∀ ℓ ∈ B.forms i s, ∀ p, S.blk p = i → ℓ p ≠ 0)
    (j : ℕ) (u : ℕ → ℕ) (ok : ℕ → BState → S.Label → Bool)
    (hok : ∀ c v, ok j c v = (Shape.redCount S B j c v == u c.1)) :
    (∑ v, cnt S B ok j v) * 2 ^ S.size j =
      ∑ s ∈ range (S.size j + 1), (B.forms j s).length * (B.flips j s).length *
        ((S.size j).choose (u s) * Fintype.card S.Label) := by
  classical
  unfold cnt
  simp only [length_filter_eq_sum]
  rw [sum_list_comm, states_sum, sum_mul]
  apply sum_congr rfl; intro s _
  rw [sum_mul]
  have hterm : ∀ k ∈ range (B.forms j s).length, (∑ φ ∈ range (B.flips j s).length,
      ∑ v, (if ok j (s, k, φ) v then 1 else 0)) * 2 ^ S.size j =
      (B.flips j s).length * ((S.size j).choose (u s) * Fintype.card S.Label) := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [sum_mul]
    have hφ : ∀ φ ∈ range (B.flips j s).length,
        (∑ v, (if ok j (s, k, φ) v then 1 else 0)) * 2 ^ S.size j =
          (S.size j).choose (u s) * Fintype.card S.Label := by
      intro φ _
      rw [sum_boole]
      have hfilt : (univ.filter fun v : S.Label => ok j (s, k, φ) v = true) =
          univ.filter fun v : S.Label =>
            ((S.block j).filter fun p => Shape.colourAt S B j (s, k, φ) p (v p) = 0).card = u s := by
        apply filter_congr; intro v _
        rw [hok]; simp [Shape.redCount]
      have := red_labels S (S.block j) (fun p y => Shape.colourAt S B j (s, k, φ) p y) ?_ (u s)
      · rw [Nat.cast_id, hfilt]; exact this
      · intro p hp
        unfold Shape.colourAt
        apply card_colour_zero
        have hmem : B.formAt j s k ∈ B.forms j s := by
          unfold Shape.Banks.formAt
          rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
        exact hB j s _ hmem p (by unfold Shape.block at hp; exact (mem_filter.mp hp).2)
    rw [sum_congr rfl hφ, sum_const, card_range, smul_eq_mul]
  rw [sum_congr rfl hterm, sum_const, card_range, smul_eq_mul]
  ring

/-- `cnt` depends only on the letters of its block. -/
theorem cnt_local (u : ℕ → ℕ → ℕ) (ok : ℕ → BState → S.Label → Bool)
    (hok : ∀ j c v, ok j c v = (Shape.redCount S B j c v == u j c.1))
    (j : ℕ) (v w : S.Label) (h : ∀ p, S.blk p = j → v p = w p) :
    cnt S B ok j v = cnt S B ok j w := by
  unfold cnt
  congr 1
  apply List.filter_congr
  intro c _
  rw [hok, hok]
  have : Shape.redCount S B j c v = Shape.redCount S B j c w := by
    unfold Shape.redCount
    congr 1
    apply filter_congr
    intro p hp
    unfold Shape.block at hp
    rw [h p (mem_filter.mp hp).2]
  rw [this]

end Levels

/-! ## The concrete shape: block sizes and capacity -/

section Concrete
open Multiscale.WidthPlan
open Policy (beta L d)

theorem size_eq (k i : ℕ) (hi : i < d k) :
    (shape k).size i = Policy.blockSize (L k) (d k) i := by
  have hle : ∀ j ∈ range (d k), (shape k).size j ≤ Policy.blockSize (L k) (d k) j :=
    fun j _ => InputsWidth.block_card_le k j
  have hsum : ∑ j ∈ range (d k), (shape k).size j = ∑ j ∈ range (d k), Policy.blockSize (L k) (d k) j := by
    rw [WidthPlan.sum_blockSize _ _ (d_pos k)]
    exact InputsWidth.sum_size (shape k)
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (mem_range.mpr hi)

theorem r_of_block (k i : ℕ) (p : Fin (shape k).L) (hp : p ∈ (shape k).block i) :
    (shape k).r p = Policy.blockBits (beta k) i := by
  unfold Shape.block at hp
  rw [mem_filter] at hp
  change Policy.blockBits (beta k) (blk k p) = _
  rw [show blk k p = i from hp.2]

theorem labelBits_eq (k : ℕ) : (shape k).labelBits = Policy.capacity (beta k) := by
  rw [← InputsWidth.sum_block_bits (shape k)]
  unfold Policy.capacity
  apply sum_congr rfl
  intro i hi
  rw [sum_congr rfl (fun p hp => r_of_block k i p hp), sum_const, smul_eq_mul]
  change (shape k).size i * _ = _
  rw [size_eq k i (mem_range.mp hi)]
  rfl

theorem labelBits_ge (k : ℕ) : 2 * L k + 2 * Policy.z k + 2 ≤ (shape k).labelBits := by
  rw [labelBits_eq]; exact (Policy.beta_feasible k).2.2

/-- `|chargedGroups| · m ≤ W`. -/
theorem NGm_le (k : ℕ) : (shape k).chargedGroups.length * m k ≤ W k := by
  have h1 := chargedGroups_length_sharp (shape k)
  have h2 := labelBits_ge k
  have hm : m k ≤ 2 ^ (Policy.z k + 1) := by
    unfold m Policy.m; rw [pow_succ]; have := Nat.one_le_two_pow (n := Policy.z k); omega
  unfold W labelBits
  calc (shape k).chargedGroups.length * m k ≤ 2 ^ L k * 2 ^ ((shape k).labelBits / 2) * 2 ^ (Policy.z k + 1) :=
        Nat.mul_le_mul h1 hm
    _ = 2 ^ (L k + (shape k).labelBits / 2 + (Policy.z k + 1)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (shape k).labelBits := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## Concrete tree levels -/

/-- Bank-size factor of block `j`: `|F_{j,s}| |Φ_{j,s}| ≤ 4^s · Bk j`. -/
def Bk (k j : ℕ) : ℕ :=
  (∑ p ∈ (shape k).block j, (shape k).r p + 2) * (((shape k).size j + 1) * (2 * (shape k).size j + 1) + 1)

theorem bank_prod_le (k j s : ℕ) :
    ((banks k).forms j s).length * ((banks k).flips j s).length ≤ 4 ^ s * Bk k j := by
  have h1 := (shape k).greedyBanks_forms_length j s
  have h2 := (shape k).greedyBanks_flips_length j s
  have hs : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have e1 : ((banks k).forms j s).length ≤ 2 ^ s * (∑ p ∈ (shape k).block j, (shape k).r p + 2) := by
    refine h1.trans ?_; nlinarith
  have e2 : ((banks k).flips j s).length ≤
      2 ^ s * (((shape k).size j + 1) * (2 * (shape k).size j + 1) + 1) := by
    refine h2.trans ?_; nlinarith
  calc _ ≤ (2 ^ s * (∑ p ∈ (shape k).block j, (shape k).r p + 2)) *
        (2 ^ s * (((shape k).size j + 1) * (2 * (shape k).size j + 1) + 1)) := Nat.mul_le_mul e1 e2
    _ = 4 ^ s * Bk k j := by
        unfold Bk; rw [show (4 : ℕ) ^ s = 2 ^ s * 2 ^ s by rw [← mul_pow]; norm_num]; ring

theorem banks_nonzero (k : ℕ) :
    ∀ i s, ∀ ℓ ∈ (banks k).forms i s, ∀ p, (shape k).blk p = i → ℓ p ≠ 0 :=
  fun i s ℓ hℓ p hp => ((shape k).greedyBanks_forms_mem i s ℓ hℓ p).1 hp

theorem block_sum_src (k j : ℕ) :
    (∑ v, cnt (shape k) (banks k) (Shape.srcOK (shape k) (banks k)) j v) * 8 ^ (shape k).size j ≤
      6 * Bk k j * 17 ^ (shape k).size j * Fintype.card (shape k).Label := by
  set n := (shape k).size j
  have h := sum_cnt (shape k) (banks k) (banks_nonzero k) j (fun s => s + Shape.target n s)
    (Shape.srcOK (shape k) (banks k)) (fun c v => rfl)
  have hst := Cover.source_states n
  have hst' : 4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s) ≤ 6 * 17 ^ n := hst
  set Wl := Fintype.card (shape k).Label
  have hle : ∑ s ∈ range (n + 1), ((banks k).forms j s).length * ((banks k).flips j s).length *
      (n.choose (s + Shape.target n s) * Wl) ≤
      Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s) := by
    rw [mul_sum]
    apply sum_le_sum; intro s _
    have := bank_prod_le k j s
    calc _ ≤ 4 ^ s * Bk k j * (n.choose (s + Shape.target n s) * Wl) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have h8 : (8 : ℕ) ^ n = 2 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
  calc (∑ v, cnt (shape k) (banks k) (Shape.srcOK (shape k) (banks k)) j v) * 8 ^ n
      = ((∑ v, cnt (shape k) (banks k) (Shape.srcOK (shape k) (banks k)) j v) * 2 ^ n) * 4 ^ n := by
        rw [h8]; ring
    _ ≤ (Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s)) * 4 ^ n := by
        rw [h]; exact Nat.mul_le_mul_right _ hle
    _ = Bk k j * Wl * (4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s)) := by ring
    _ ≤ Bk k j * Wl * (6 * 17 ^ n) := Nat.mul_le_mul_left _ hst'
    _ = _ := by ring

theorem block_sum_dst (k j : ℕ) :
    (∑ v, cnt (shape k) (banks k) (Shape.dstOK (shape k) (banks k)) j v) * 8 ^ (shape k).size j ≤
      6 * Bk k j * 17 ^ (shape k).size j * Fintype.card (shape k).Label := by
  set n := (shape k).size j
  have h := sum_cnt (shape k) (banks k) (banks_nonzero k) j (fun s => Shape.target n s)
    (Shape.dstOK (shape k) (banks k)) (fun c v => rfl)
  have hst := Cover.dest_states n
  have hst' : 4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s) ≤ 6 * 17 ^ n := hst
  have hsym : ∀ s, n.choose (Shape.target n s) = n.choose (n - Shape.target n s) := fun s =>
    (Nat.choose_symm (by unfold Shape.target; omega)).symm
  set Wl := Fintype.card (shape k).Label
  have hle : ∑ s ∈ range (n + 1), ((banks k).forms j s).length * ((banks k).flips j s).length *
      (n.choose (Shape.target n s) * Wl) ≤
      Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s) := by
    rw [mul_sum]
    apply sum_le_sum; intro s _
    have := bank_prod_le k j s
    rw [hsym]
    calc _ ≤ 4 ^ s * Bk k j * (n.choose (n - Shape.target n s) * Wl) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have h8 : (8 : ℕ) ^ n = 2 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
  calc (∑ v, cnt (shape k) (banks k) (Shape.dstOK (shape k) (banks k)) j v) * 8 ^ n
      = ((∑ v, cnt (shape k) (banks k) (Shape.dstOK (shape k) (banks k)) j v) * 2 ^ n) * 4 ^ n := by
        rw [h8]; ring
    _ ≤ (Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s)) * 4 ^ n := by
        rw [h]; exact Nat.mul_le_mul_right _ hle
    _ = Bk k j * Wl * (4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s)) := by ring
    _ ≤ Bk k j * Wl * (6 * 17 ^ n) := Nat.mul_le_mul_left _ hst'
    _ = _ := by ring

/-- `|level ok (i+1)| · 8^{S_i} ≤ W · Π_{j ≤ i} 6 Bk_j · 17^{S_i}`. -/
theorem level_mul_le (k i : ℕ) (u : ℕ → ℕ → ℕ) (ok : ℕ → BState → (shape k).Label → Bool)
    (hok : ∀ j c v, ok j c v = (Shape.redCount (shape k) (banks k) j c v == u j c.1))
    (hblock : ∀ j, (∑ v, cnt (shape k) (banks k) ok j v) * 8 ^ (shape k).size j ≤
      6 * Bk k j * 17 ^ (shape k).size j * Fintype.card (shape k).Label) :
    ((shape k).level (banks k) ok (i + 1)).length * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j) := by
  set Wl := Fintype.card (shape k).Label
  have hW : 0 < Wl := Fintype.card_pos
  have hind := prod_indep (shape k) (cnt (shape k) (banks k) ok)
    (fun j v w h => cnt_local (shape k) (banks k) u ok hok j v w h) (i + 1)
  rw [← level_length_eq] at hind
  set N := ((shape k).level (banks k) ok (i + 1)).length
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hW (i + 1))
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  calc (N * ∏ j ∈ range (i + 1), 8 ^ (shape k).size j) * Wl ^ (i + 1)
      = (N * Wl ^ (i + 1)) * ∏ j ∈ range (i + 1), 8 ^ (shape k).size j := by ring
    _ = Wl * ∏ j ∈ range (i + 1), ((∑ v, cnt (shape k) (banks k) ok j v) * 8 ^ (shape k).size j) := by
        rw [hind, prod_mul_distrib]; ring
    _ ≤ Wl * ∏ j ∈ range (i + 1), (6 * Bk k j * 17 ^ (shape k).size j * Wl) := by
        apply Nat.mul_le_mul_left
        exact prod_le_prod' fun j _ => hblock j
    _ = ((Wl * ∏ j ∈ range (i + 1), (6 * Bk k j)) * ∏ j ∈ range (i + 1), 17 ^ (shape k).size j) *
          Wl ^ (i + 1) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range]; ring

theorem prefix_eq (k i : ℕ) (hi : i < d k) :
    ∑ j ∈ range (i + 1), (shape k).size j = Policy.prefixSize (L k) (d k) i := by
  unfold Policy.prefixSize
  apply sum_congr rfl
  intro j hj
  exact size_eq k j (by have := mem_range.mp hj; omega)

/-- The policy inequality `2^{r_i} 17^{2 S_i} ≤ 4^β 8^{2 S_i}`. -/
theorem bitsAt_spec (k i : ℕ) (hi : i < d k) :
    2 ^ Policy.blockBits (beta k) i * 17 ^ (2 * Policy.prefixSize (L k) (d k) i) ≤
      2 ^ (2 * beta k) * 8 ^ (2 * Policy.prefixSize (L k) (d k) i) := by
  have hr := (Policy.beta_feasible k).2.1 i hi
  set S := Policy.prefixSize (L k) (d k) i
  set x := 2 ^ (2 * beta k) * 8 ^ (2 * S) / 17 ^ (2 * S)
  have hbb : Policy.blockBits (beta k) i = Nat.log 2 x := rfl
  have hx : x ≠ 0 := by
    intro h0; rw [hbb, h0, Nat.log_zero_right] at hr; omega
  have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx
  have h2 : x * 17 ^ (2 * S) ≤ 2 ^ (2 * beta k) * 8 ^ (2 * S) := Nat.div_mul_le_self _ _
  rw [hbb]
  exact (Nat.mul_le_mul_right _ h1).trans h2

theorem Ab_succ_le (k i : ℕ) :
    2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1 ≤
      (2 * (shape k).size i + 1) * 2 ^ Policy.blockBits (beta k) i := by
  rw [sum_congr rfl (fun p hp => by rw [r_of_block k i p hp]), sum_const, smul_eq_mul]
  change 2 * ((shape k).size i * _) + 1 ≤ _
  have : 1 ≤ 2 ^ Policy.blockBits (beta k) i := Nat.one_le_two_pow
  rw [Nat.mul_sub, mul_one,
    show (2 * (shape k).size i + 1) * 2 ^ Policy.blockBits (beta k) i =
      2 * ((shape k).size i * 2 ^ Policy.blockBits (beta k) i) + 2 ^ Policy.blockBits (beta k) i by ring]
  omega

/-- `P' = L + 2β + 4` as a natural number. -/
def Pn (k : ℕ) : ℕ := L k + 2 * beta k + 4

theorem size_le_L (k j : ℕ) : (shape k).size j ≤ L k := by
  unfold Shape.size
  exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]; rfl)

theorem six_Bk_le (k j : ℕ) : 6 * Bk k j ≤ Pn k ^ 7 := by
  have hA : ∑ p ∈ (shape k).block j, (shape k).r p ≤ L k * (2 * beta k) :=
    (sum_le_sum_of_subset (subset_univ _)).trans (labelBits_le k)
  have hn := size_le_L k j
  unfold Bk Pn
  set n := (shape k).size j
  set A := ∑ p ∈ (shape k).block j, (shape k).r p
  set P := L k + 2 * beta k + 4
  have hP4 : 4 ≤ P := by omega
  have h1 : A + 2 ≤ P ^ 2 := by
    have hm := Nat.mul_le_mul (show L k + 2 ≤ P by omega) (show 2 * beta k + 2 ≤ P by omega)
    have : L k * (2 * beta k) + 2 ≤ (L k + 2) * (2 * beta k + 2) := by nlinarith
    rw [pow_two]; omega
  have h2 : (n + 1) * (2 * n + 1) + 1 ≤ P ^ 3 := by
    have : n + 1 ≤ P := by omega
    have : 2 * n + 1 ≤ 2 * P := by omega
    have : (n + 1) * (2 * n + 1) + 1 ≤ P * (2 * P) + 1 := by nlinarith
    nlinarith
  have h6 : 6 ≤ P ^ 2 := by nlinarith
  calc 6 * ((A + 2) * ((n + 1) * (2 * n + 1) + 1)) ≤ P ^ 2 * (P ^ 2 * P ^ 3) :=
        Nat.mul_le_mul h6 (Nat.mul_le_mul h1 h2)
    _ = P ^ 7 := by ring

/-- The squared level bound in natural numbers. -/
theorem level_sq_le (k i : ℕ) (hi : i < d k) (N : ℕ)
    (hN : N * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j)) :
    N ^ 2 * (2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1) ≤
      (W k * Pn k ^ (7 * (i + 1) + 1) * 2 ^ beta k) ^ 2 := by
  rw [prefix_eq k i hi] at hN
  set S := Policy.prefixSize (L k) (d k) i
  set M := ∏ j ∈ range (i + 1), 6 * Bk k j
  have hWl : Fintype.card (shape k).Label = W k := card_label _
  rw [hWl] at hN
  have hM : M ≤ Pn k ^ (7 * (i + 1)) := by
    calc M ≤ ∏ _j ∈ range (i + 1), Pn k ^ 7 := prod_le_prod' fun j _ => six_Bk_le k j
      _ = _ := by rw [prod_const, card_range, ← pow_mul]
  have hA := Ab_succ_le k i
  have hb := bitsAt_spec k i hi
  have hn : 2 * (shape k).size i + 1 ≤ Pn k ^ 2 := by
    have := size_le_L k i; unfold Pn; rw [pow_two]; nlinarith
  set Ab1 := 2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1
  set r := Policy.blockBits (beta k) i
  have hsq : (N * 8 ^ S) ^ 2 ≤ (W k * M * 17 ^ S) ^ 2 := Nat.pow_le_pow_left hN 2
  have key : N ^ 2 * Ab1 * 8 ^ (2 * S) ≤
      (W k * M) ^ 2 * (2 * (shape k).size i + 1) * 2 ^ (2 * beta k) * 8 ^ (2 * S) := by
    calc N ^ 2 * Ab1 * 8 ^ (2 * S) = (N * 8 ^ S) ^ 2 * Ab1 := by rw [pow_mul']; ring
      _ ≤ (W k * M * 17 ^ S) ^ 2 * ((2 * (shape k).size i + 1) * 2 ^ r) := Nat.mul_le_mul hsq hA
      _ = (W k * M) ^ 2 * (2 * (shape k).size i + 1) * (2 ^ r * 17 ^ (2 * S)) := by
          rw [pow_mul' 17]; ring
      _ ≤ (W k * M) ^ 2 * (2 * (shape k).size i + 1) * (2 ^ (2 * beta k) * 8 ^ (2 * S)) :=
          Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have key2 := Nat.le_of_mul_le_mul_right key (by positivity)
  calc N ^ 2 * Ab1 ≤ (W k * M) ^ 2 * (2 * (shape k).size i + 1) * 2 ^ (2 * beta k) := key2
    _ ≤ (W k * Pn k ^ (7 * (i + 1))) ^ 2 * Pn k ^ 2 * 2 ^ (2 * beta k) := by
        gcongr
    _ = _ := by rw [pow_mul']; ring

end Concrete

end Multiscale.CountingLabels


