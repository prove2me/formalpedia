-- Prove2me | Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
-- name    : DSubmissionMultiscaleInputsWidth
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:44:12.096387+00:00
-- url     : https://prove2.me/theorems/e06b00f2-90e6-56f5-b6bf-2f05574453f0
-- title:
--   D module Submission.Multiscale.InputsWidth
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_89.hex_54.Def_DSubmissionMultiscaleTopLevel
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_52.hex_97.Def_DSubmissionMultiscaleBank
import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscaleBoundaryOK
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false

/-! # Two counting fields of `Multiscale.TopLevel.Inputs`

* `width_le` (constant `2`): every callback of one bank traversal has width at most
  `2 · Q k · f k`. Tree nodes call at `f·|axes|` with at most `2a` flagged aux axes,
  free endpoints at `f·2hs`, `f·2hd` with `hs, hd ≤ a`, the charged bundles at
  `f·2(a+1)`, and `a + 1 = Σ_p 2^(r p) ≤ Q k` (positions grouped by block).
* `boundary_cap` (degree `25`): eventually (once `f k > 0`) every adjacent boundary
  cap is at most `(2^k + 2)^25`. Every term of `Shape.boundaryCap` is bounded by a
  power of `X = 2^k`: `2^labelBits`, the row counts, `V = 2^low` and `2(m+a)` are at
  most `X`, every tree level has at most `(2^labelBits)^10` nodes, and the key,
  group and directory sizes are products of these; the sum is at most `54·X^21`. -/

namespace Multiscale.InputsWidth
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Filter
open AdaptiveDFT
open AdaptiveDFT.RectangleBankAccumulationRAM (incidenceCount entries)
open Multiscale.WidthPlan Multiscale.TopLevel
open Multiscale.Shape (BState flags flag states level srcOK dstOK)
open Policy (beta L d)

/-! ## Tree flag widths -/

theorem axes_flags_card (S : Shape) (B : S.Banks) (m : ℕ) (want : OAI.PowerSaving.Binary.F)
    (i : ℕ) (c : BState) (v : S.Label) :
    (LinearBundleRAM.axes (flags S B m want i c v)).card ≤ 2 * S.auxDim := by
  have hH : S.H m = m + S.auxDim := rfl
  have hsub : LinearBundleRAM.axes (flags S B m want i c v) ⊆
      Finset.Ico m (m + S.auxDim) ∪ Finset.Ico (S.H m + m) (S.H m + m + S.auxDim) := by
    intro j hj
    unfold LinearBundleRAM.axes flags at hj
    rw [Finset.mem_filter, Tape.len_tab, Finset.mem_range] at hj
    obtain ⟨hj1, hj2⟩ := hj
    rw [Tape.look_tab, if_pos hj1] at hj2
    have hc : m ≤ j % S.H m ∧ j % S.H m < m + S.auxDim := by
      by_contra hc
      apply hj2
      unfold flag; dsimp only; rw [dif_neg (fun h => absurd h hc)]
    simp only [Finset.mem_union, Finset.mem_Ico]
    rcases Nat.lt_or_ge j (S.H m) with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hc; omega
    · have : j % S.H m = j - S.H m := by
        rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hc; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ = 2 * S.auxDim := by simp; omega

theorem treeCallbacks_le (S : Shape) (f R : ℕ) (D : Tape TreeBundleRAM.Descriptor.T)
    (hD : ∀ e < D.len, (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card ≤ 2 * S.auxDim) :
    ∀ u ∈ Shape.treeCallbacks f R D, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold Shape.treeCallbacks at hu
  obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp hu
  rw [(List.mem_replicate.mp hu).2]
  exact Nat.mul_le_mul_left _ ((hD e (List.mem_range.mp he)).trans (by omega))

/-- Every callback width of a boundary is at most `f·2(a+1)`. -/
theorem boundaryCallbacks_le (S : Shape) (B : S.Banks) (m f t src dst : ℕ) :
    ∀ u ∈ S.boundaryCallbacks B m f t src dst, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold Shape.boundaryCallbacks at hu
  simp only [List.mem_append] at hu
  rcases hu with (((hu | hu) | hu) | hu) | hu
  · unfold Shape.ingressCallbacks at hu
    obtain ⟨i, -, hu⟩ := List.mem_flatMap.mp hu
    refine treeCallbacks_le S f _ _ (fun e he => ?_) u hu
    have he' : e < (S.level B (Shape.srcOK S B) (i+1)).length := he
    rw [(S.ingressLevel_look B m i e he').2]
    exact axes_flags_card S B m _ _ _ _
  · unfold Shape.freeCallbacks at hu
    obtain ⟨σ, hσ, hu⟩ := List.mem_flatMap.mp hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [(List.mem_replicate.mp hu).2]
      exact Nat.mul_le_mul_left _ (by have := S.hsOf_le B hσ; omega)
    · rw [(List.mem_replicate.mp hu).2]
      exact Nat.mul_le_mul_left _ (by have := S.hdOf_le σ; omega)
  · unfold Shape.egressCallbacks at hu
    obtain ⟨i, -, hu⟩ := List.mem_flatMap.mp hu
    refine treeCallbacks_le S f _ _ (fun e he => ?_) u hu
    have he' : e < (S.level B (Shape.dstOK S B) (S.d - 1 - i + 1)).length := he
    rw [(S.egressLevel_look B m _ e he').2]
    exact axes_flags_card S B m _ _ _ _
  · unfold Shape.chargedCallbacks at hu
    obtain ⟨_, -, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨j, -, hu⟩ := List.mem_flatMap.mp hu
    rw [(List.mem_replicate.mp hu).2]
  · unfold Shape.sentinelCallbacks at hu
    simp only [List.mem_cons, List.mem_flatMap] at hu
    rcases hu with rfl | rfl | ⟨σ, hσ, hu⟩
    · exact Nat.zero_le _
    · exact le_rfl
    · simp only [List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact Nat.mul_le_mul_left _ (by have := S.hsOf_le B hσ; omega)
      · exact Nat.mul_le_mul_left _ (by have := S.hdOf_le σ; omega)

/-! ## The ambient dimension `Q` -/

theorem block_card_le (k i : ℕ) :
    ((shape k).block i).card ≤ Policy.blockSize (L k) (d k) i := by
  set lo := ∑ j ∈ range i, Policy.blockSize (L k) (d k) j with hlo
  have hP : Policy.prefixSize (L k) (d k) i = lo + Policy.blockSize (L k) (d k) i := by
    unfold Policy.prefixSize; rw [sum_range_succ]
  have hsub : ((shape k).block i).map Fin.valEmbedding ⊆
      Finset.Ico lo (lo + Policy.blockSize (L k) (d k) i) := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    unfold Shape.block at hp
    rw [mem_filter] at hp
    have hb : Nat.find (exists_block k p) = i := hp.2
    have h1 := Nat.find_spec (exists_block k p)
    rw [hb] at h1
    have h2 : lo ≤ p.val := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · simp [lo, h0]
      · have h3 := Nat.find_min (exists_block k p) (show i - 1 < Nat.find (exists_block k p) by omega)
        have h4 : Policy.prefixSize (L k) (d k) (i - 1) = lo := by
          unfold Policy.prefixSize; rw [Nat.sub_add_cancel h0]
        omega
    simp only [Fin.valEmbedding_apply, Finset.mem_Ico]
    omega
  have := Finset.card_le_card hsub
  rwa [Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left] at this

theorem sum_two_pow_r_le (k : ℕ) : ∑ p : Fin (shape k).L, 2 ^ (shape k).r p ≤ Policy.Q k := by
  have hfib : ∑ p : Fin (shape k).L, 2 ^ (shape k).r p =
      ∑ i ∈ range (d k), ∑ p ∈ univ.filter (fun p => (shape k).blk p = i), 2 ^ (shape k).r p :=
    (Finset.sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (blk_lt k p)) _).symm
  rw [hfib]
  unfold Policy.Q
  apply Finset.sum_le_sum
  intro i _
  have : ∀ p ∈ univ.filter (fun p => (shape k).blk p = i),
      2 ^ (shape k).r p = 2 ^ Policy.bits k i := by
    intro p hp
    rw [mem_filter] at hp
    show 2 ^ Policy.blockBits (beta k) (blk k p) = _
    rw [show blk k p = i from hp.2]; rfl
  rw [Finset.sum_congr rfl this, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (block_card_le k i)

theorem aux_succ_le (k : ℕ) : a k + 1 ≤ Policy.Q k := by
  have hsum : ∑ p : Fin (shape k).L, (2 ^ (shape k).r p - 1) + ∑ _p : Fin (shape k).L, 1 =
      ∑ p : Fin (shape k).L, 2 ^ (shape k).r p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p _ => Nat.sub_add_cancel Nat.one_le_two_pow)
  have e1 : ∑ _p : Fin (shape k).L, (1 : ℕ) = (shape k).L := by simp
  have hL := L_pos k
  have hle := sum_two_pow_r_le k
  have : (shape k).L = L k := rfl
  unfold a Shape.auxDim Shape.outTotal
  omega

/-- **Width field.** Every callback of one bank traversal has width at most `2·Q·f`. -/
theorem width_le : ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ u ∈ travCalls k, u ≤ c * Policy.Q k * f k := by
  refine ⟨2, Eventually.of_forall fun k u hu => ?_⟩
  have key : ∀ src dst, ∀ u ∈ Shape.boundaryCallbacks (banks k) (m k) (f k) (t k) src dst,
      u ≤ 2 * Policy.Q k * f k := by
    intro src dst u hu
    have h1 := boundaryCallbacks_le (shape k) (banks k) (m k) (f k) (t k) src dst u hu
    have h2 := aux_succ_le k
    have h3 : f k * (2 * ((shape k).auxDim + 1)) ≤ f k * (2 * Policy.Q k) :=
      Nat.mul_le_mul_left _ (by unfold a at h2; omega)
    calc u ≤ _ := h1.trans h3
      _ = 2 * Policy.Q k * f k := by ring
  unfold travCalls at hu
  obtain ⟨i, -, hu⟩ := List.mem_flatMap.mp hu
  rcases List.mem_append.mp hu with hu | hu
  · exact key _ _ u hu
  · exact key _ _ u hu

/-! ## List-length bookkeeping -/

theorem flatMap_length_le {α β : Type*} (l : List α) (g : α → List β) (M : ℕ)
    (h : ∀ x ∈ l, (g x).length ≤ M) : (l.flatMap g).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [Nat.succ_mul]; omega

theorem flatMap_range_length_le {β : Type*} (n : ℕ) (g : ℕ → List β) (M : ℕ)
    (h : ∀ i < n, (g i).length ≤ M) : ((List.range n).flatMap g).length ≤ n * M := by
  have := flatMap_length_le (List.range n) g M (fun i hi => h i (List.mem_range.mp hi))
  rwa [List.length_range] at this

theorem sum_map_le {α : Type*} (l : List α) (g : α → ℕ) (M : ℕ) (h : ∀ x ∈ l, g x ≤ M) :
    (l.map g).sum ≤ l.length * M := by
  have := List.sum_le_card_nsmul (l.map g) M (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h y hy)
  rwa [List.length_map, smul_eq_mul] at this

theorem incidence_tab_le (n M : ℕ) (F : ℕ → Tape (ℕ × ℕ)) (h : ∀ l < n, (F l).len ≤ M) :
    incidenceCount (Tape.tab n F) ≤ n * M := by
  unfold incidenceCount entries
  rw [Tape.len_tab]
  calc ∑ l ∈ range n, ((Tape.tab n F).look l (Tape.empty _)).len ≤ ∑ _l ∈ range n, M :=
        Finset.sum_le_sum fun l hl => by
          rw [mem_range] at hl
          rw [Tape.look_tab, if_pos hl]; exact h l hl
    _ = n * M := by simp

/-! ## Plan sizes of a greedy shape -/

section Sizes
variable (S : Shape)

theorem states_numeric (n A : ℕ) :
    (n + 1) * ((2 ^ n * (A + 1) + 1) * ((n + 1) * 2 ^ n * (2 * n + 1) + 1)) ≤
      2 ^ (5 * n + A + 3) := by
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hA : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
  have hn2 : 2 * n + 1 ≤ 2 * 2 ^ n := by omega
  have hX : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hY : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have e : 2 ^ (5 * n + A + 3) = 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ A * 8 := by
    rw [pow_add, pow_add, mul_comm 5 n, pow_mul]; ring
  rw [e]
  generalize (2 : ℕ) ^ n = X at *
  generalize (2 : ℕ) ^ A = Y at *
  have h1 : X * (A + 1) + 1 ≤ 2 * (X * Y) := by
    have := Nat.mul_le_mul_left X hA
    have : 1 ≤ X * Y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have h2 : (n + 1) * X * (2 * n + 1) + 1 ≤ 4 * (X * X * X) := by
    have a1 : (n + 1) * X ≤ X * X := Nat.mul_le_mul_right _ hn
    have a2 : (n + 1) * X * (2 * n + 1) ≤ X * X * (2 * X) := Nat.mul_le_mul a1 hn2
    have : 1 ≤ X * X * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : X * X * (2 * X) = 2 * (X * X * X) := by ring
    omega
  calc (n + 1) * ((X * (A + 1) + 1) * ((n + 1) * X * (2 * n + 1) + 1))
      ≤ X * ((2 * (X * Y)) * (4 * (X * X * X))) := Nat.mul_le_mul hn (Nat.mul_le_mul h1 h2)
    _ = X * X * X * X * X * Y * 8 := by ring

/-- Block states: `2^(5n + A + 3)` for a block of size `n` and `A` bits. -/
theorem states_length_le (i : ℕ) :
    (states S S.greedyBanks i).length ≤ 2 ^ (5 * S.size i + ∑ p ∈ S.block i, S.r p + 3) := by
  refine le_trans ?_ (states_numeric (S.size i) (∑ p ∈ S.block i, S.r p))
  unfold states
  apply flatMap_range_length_le
  intro s hs
  have hs' : 2 ^ s ≤ 2 ^ S.size i := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine (flatMap_range_length_le _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ ((S.greedyBanks_forms_length i s).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs') 1)))
  intro _ _
  rw [List.length_map, List.length_range]
  exact (S.greedyBanks_flips_length i s).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs')) 1)

/-- Level `n` of either tree. -/
theorem level_length_le (ok : ℕ → BState → S.Label → Bool) (n : ℕ) :
    (level S S.greedyBanks ok n).length ≤
      2 ^ S.labelBits * 2 ^ (∑ i ∈ range n, (5 * S.size i + ∑ p ∈ S.block i, S.r p + 3)) := by
  induction n with
  | zero => simp [level, S.labels_length]
  | succ n ih =>
    rw [sum_range_succ, pow_add, ← mul_assoc]
    simp only [level]
    refine (flatMap_length_le _ _ (states S S.greedyBanks n).length ?_).trans
      (Nat.mul_le_mul ih (states_length_le S n))
    intro x _
    rw [List.length_map]
    exact List.length_filter_le _ _

theorem sum_size : ∑ i ∈ range S.d, S.size i = S.L := by
  unfold Shape.size Shape.block
  rw [← Finset.card_eq_sum_card_fiberwise (fun p _ => mem_range.mpr (S.blk_lt p))]
  simp

theorem sum_block_bits : ∑ i ∈ range S.d, ∑ p ∈ S.block i, S.r p = S.labelBits := by
  unfold Shape.block Shape.labelBits
  exact Finset.sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (S.blk_lt p)) _

theorem L_le_labelBits (hr : ∀ p, 0 < S.r p) : S.L ≤ S.labelBits := by
  unfold Shape.labelBits
  calc S.L = ∑ _p : Fin S.L, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun p _ => hr p

/-- Every level up to `d` has at most `2^(10·labelBits)` nodes. -/
theorem level_le (hr : ∀ p, 0 < S.r p) (hd : S.d ≤ S.L) (ok : ℕ → BState → S.Label → Bool)
    (n : ℕ) (hn : n ≤ S.d) :
    (level S S.greedyBanks ok n).length ≤ (2 ^ S.labelBits) ^ 10 := by
  refine (level_length_le S ok n).trans ?_
  have hsub : ∑ i ∈ range n, (5 * S.size i + ∑ p ∈ S.block i, S.r p + 3) ≤
      ∑ i ∈ range S.d, (5 * S.size i + ∑ p ∈ S.block i, S.r p + 3) :=
    Finset.sum_le_sum_of_subset (range_subset_range.mpr hn)
  have heq : ∑ i ∈ range S.d, (5 * S.size i + ∑ p ∈ S.block i, S.r p + 3) =
      5 * S.L + S.labelBits + 3 * S.d := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_size S, sum_block_bits S, sum_const, card_range,
      smul_eq_mul]; ring
  have hL := L_le_labelBits S hr
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)


theorem keyList_length_le (B : S.Banks) :
    (S.keyList B).length ≤ 2 ^ S.labelBits * 2 ^ S.labelBits := by
  unfold Shape.keyList
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_map]
  unfold Shape.freePairs
  refine (List.length_filter_le _ _).trans ?_
  unfold Shape.pairList
  refine (flatMap_length_le _ _ (2 ^ S.labelBits) ?_).trans ?_
  · intro v _; rw [List.length_map, S.labels_length]
  · rw [S.labels_length]

theorem chargedGroups_length_le :
    (S.chargedGroups).length ≤ 2 ^ S.L * 2 ^ S.labelBits := by
  unfold Shape.chargedGroups
  refine (flatMap_length_le _ _ (2 ^ S.labelBits) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro J _
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans S.labels_length.le
  · unfold Shape.chargedSets
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_map, List.length_range]

theorem members_length_le (g : Finset (Fin S.L) × S.Label) :
    (S.members g).length ≤ 2 ^ S.labelBits := by
  unfold Shape.members
  exact (List.length_filter_le _ _).trans S.labels_length.le

theorem freeDirectory_le (B : S.Banks) :
    incidenceCount (S.freeDirectory B) ≤
      (level S B (dstOK S B) S.d).length * (S.keyList B).length := by
  unfold Shape.freeDirectory
  apply incidence_tab_le
  intro l _
  dsimp only
  rw [Tape.len_tab]
  exact (List.length_filterMap_le _ _).trans (List.length_zipIdx).le

theorem egressFold_le (B : S.Banks) (i : ℕ) :
    incidenceCount (S.egressFold B i) ≤
      (level S B (dstOK S B) i).length * (level S B (dstOK S B) (i + 1)).length := by
  unfold Shape.egressFold
  apply incidence_tab_le
  intro l _
  dsimp only
  rw [Tape.len_tab]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_range, S.parents_length]

theorem chargedDirectory_le :
    incidenceCount (S.chargedDirectory) ≤ 2 ^ S.labelBits * (S.chargedGroups).length := by
  unfold Shape.chargedDirectory
  apply incidence_tab_le
  intro l _
  dsimp only
  rw [Tape.len_tab]
  exact (List.length_filterMap_le _ _).trans (List.length_zipIdx).le

theorem ell_le (σ : S.Key) : S.ell σ ≤ S.labelBits := by
  unfold Shape.ell Shape.labelBits
  exact (Finset.sum_le_sum fun p _ => Nat.sub_le (S.r p) 1).trans
    (Finset.sum_le_sum_of_subset (subset_univ _))

/-- The cap of one boundary of a greedy shape is at most `54·X^21` once `X` dominates
the label count, the local volume, the row count and the column length. -/
theorem boundaryCap_le (hr : ∀ p, 0 < S.r p) (hd : S.d ≤ S.L) (m f t src dst X : ℕ)
    (hlb : 2 ^ S.labelBits ≤ X) (hV : 2 ^ (f * (2 * (m + S.auxDim))) ≤ X)
    (hc : 2 ^ (2 * t) ≤ X) (hma : 2 * (m + S.auxDim) ≤ X) :
    S.boundaryCap S.greedyBanks m f t src dst ≤ 54 * X ^ 21 := by
  set B := S.greedyBanks with hB
  have hX : 1 ≤ X := le_trans Nat.one_le_two_pow hlb
  have hpw : ∀ j ≤ 21, X ^ j ≤ X ^ 21 := fun j hj => Nat.pow_le_pow_right hX hj
  have hX1 : X ≤ X ^ 21 := by simpa using hpw 1 (by norm_num)
  have hL := L_le_labelBits S hr
  have hlbX : S.labelBits ≤ X := (Nat.lt_two_pow_self).le.trans hlb
  have hdX : S.d ≤ X := by omega
  have h2L : 2 ^ S.L ≤ X := (Nat.pow_le_pow_right (by norm_num) hL).trans hlb
  have hlev : ∀ ok : ℕ → BState → S.Label → Bool, ∀ n ≤ S.d,
      (level S B ok n).length ≤ X ^ 10 := fun ok n hn =>
    (level_le S hr hd ok n hn).trans (Nat.pow_le_pow_left hlb 10)
  -- the terms
  have t2 : (2 * t).choose src ≤ X := (Nat.choose_le_two_pow _ _).trans hc
  have t3 : (2 * t).choose dst ≤ X := (Nat.choose_le_two_pow _ _).trans hc
  have t8 : ∑ i ∈ range (S.d + 1),
      ((level S B (srcOK S B) i).length + (level S B (dstOK S B) i).length) ≤ 4 * X ^ 21 := by
    calc _ ≤ ∑ _i ∈ range (S.d + 1), 2 * X ^ 10 := Finset.sum_le_sum fun i hi => by
            have := mem_range.mp hi
            have h1 := hlev (srcOK S B) i (by omega)
            have h2 := hlev (dstOK S B) i (by omega)
            omega
      _ = (S.d + 1) * (2 * X ^ 10) := by simp
      _ ≤ (2 * X) * (2 * X ^ 10) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * X ^ 11 := by ring
      _ ≤ 4 * X ^ 21 := Nat.mul_le_mul_left _ (hpw 11 (by norm_num))
  have hkey : (S.keyList B).length ≤ X ^ 2 :=
    (keyList_length_le S B).trans ((Nat.mul_le_mul hlb hlb).trans (by rw [pow_two]))
  have t10 : incidenceCount (S.freeDirectory B) ≤ X ^ 21 :=
    (freeDirectory_le S B).trans ((Nat.mul_le_mul (hlev _ _ le_rfl) hkey).trans
      (by rw [← pow_add]; exact hpw _ (by norm_num)))
  have t11 : ∑ i ∈ range S.d, incidenceCount (S.egressFold B i) ≤ X ^ 21 := by
    calc _ ≤ ∑ _i ∈ range S.d, X ^ 10 * X ^ 10 := Finset.sum_le_sum fun i hi => by
            have := mem_range.mp hi
            exact (egressFold_le S B i).trans
              (Nat.mul_le_mul (hlev _ _ (by omega)) (hlev _ _ (by omega)))
      _ = S.d * (X ^ 10 * X ^ 10) := by simp
      _ ≤ X * (X ^ 10 * X ^ 10) := Nat.mul_le_mul_right _ hdX
      _ = X ^ 21 := by ring
  have hgr : (S.chargedGroups).length ≤ X ^ 2 :=
    (chargedGroups_length_le S).trans ((Nat.mul_le_mul h2L hlb).trans (by rw [pow_two]))
  have t13 : incidenceCount (S.chargedDirectory) ≤ X ^ 21 :=
    (chargedDirectory_le S).trans ((Nat.mul_le_mul hlb hgr).trans
      (by rw [← pow_succ']; exact hpw _ (by norm_num)))
  have t14 : ((S.keyList B).map fun σ =>
      2 ^ S.ell σ + 3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ).sum ≤
        5 * X ^ 21 := by
    refine (sum_map_le _ _ (X + 3 * (X * X) + X) fun σ _ => ?_).trans ?_
    · have h1 : 2 ^ S.ell σ ≤ X := (Nat.pow_le_pow_right (by norm_num) (ell_le S σ)).trans hlb
      have h2 := Nat.mul_le_mul h1 hV
      have h3 := ell_le S σ
      omega
    · calc (S.keyList B).length * (X + 3 * (X * X) + X)
          ≤ X ^ 2 * (X ^ 2 + 3 * X ^ 2 + X ^ 2) := by
            apply Nat.mul_le_mul hkey
            have : X ≤ X ^ 2 := by simpa using Nat.pow_le_pow_right hX (show 1 ≤ 2 by norm_num)
            rw [← pow_two]; omega
        _ = 5 * X ^ 4 := by ring
        _ ≤ 5 * X ^ 21 := Nat.mul_le_mul_left _ (hpw 4 (by norm_num))
  have t15 : ((S.chargedGroups).map fun g => (S.members g).length).sum ≤ X ^ 21 :=
    (sum_map_le _ _ _ fun g _ => members_length_le S g).trans
      ((Nat.mul_le_mul hgr hlb).trans (by rw [← pow_succ]; exact hpw _ (by norm_num)))
  have hp1 : 1 ≤ X ^ 21 := Nat.one_le_pow _ _ hX
  unfold Shape.boundaryCap
  dsimp only
  have hm : m ≤ X := by omega
  have hlb21 := hlb.trans hX1
  have hV21 := hV.trans hX1
  have hma21 := hma.trans hX1
  have hd21 := hdX.trans hX1
  have hm21 := hm.trans hX1
  have t2' := t2.trans hX1
  have t3' := t3.trans hX1
  have hkey' := hkey.trans (hpw 2 (by norm_num))
  have hgr' := hgr.trans (hpw 2 (by norm_num))
  omega

end Sizes

theorem shape_d_le (k : ℕ) : (shape k).d ≤ (shape k).L := by
  show max 1 (Nat.sqrt (L k)) ≤ L k
  exact max_le (L_pos k) (Nat.sqrt_le_self _)

/-- **Cap field.** Every adjacent boundary cap is at most `(2^k + 2)^25` once `f > 0`. -/
theorem boundary_cap : ∃ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ src dst, src ≤ t k → dst ≤ t k →
    (src + 1 = dst ∨ dst + 1 = src) →
    Shape.boundaryCap (banks k) (m k) (f k) (t k) src dst ≤ (2 ^ k + 2) ^ d := by
  refine ⟨25, ?_⟩
  filter_upwards [eventually_f_pos] with k hf src dst _ _ _
  have h1 := f_pos_imp k hf
  have hlow := low_le_k k
  have htl := t_le_low k hf
  have hkX : k < 2 ^ k := Nat.lt_two_pow_self
  have hlowe : f k * (2 * (m k + (shape k).auxDim)) = low k := by unfold low a; ring
  have hlb : 2 ^ (shape k).labelBits ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by unfold labelBits at h1; omega)
  have hV : 2 ^ (f k * (2 * (m k + (shape k).auxDim))) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by rw [hlowe]; exact hlow)
  have hc : 2 ^ (2 * t k) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hma : 2 * (m k + (shape k).auxDim) ≤ 2 ^ k := by
    have : 2 * (m k + (shape k).auxDim) ≤ low k := by
      rw [← hlowe]; exact Nat.le_mul_of_pos_left _ hf
    omega
  have hcap := boundaryCap_le (shape k) (r_pos k) (shape_d_le k) (m k) (f k) (t k) src dst
    (2 ^ k) hlb hV hc hma
  refine hcap.trans ?_
  generalize (2 : ℕ) ^ k = X at *
  have hX : 1 ≤ X := by omega
  calc 54 * X ^ 21 ≤ (X + 2) ^ 4 * X ^ 21 := by
        apply Nat.mul_le_mul_right
        calc 54 ≤ 3 ^ 4 := by norm_num
          _ ≤ (X + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (X + 2) ^ 4 * (X + 2) ^ 21 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 21)
    _ = (X + 2) ^ 25 := by rw [← pow_add]

end Multiscale.InputsWidth


