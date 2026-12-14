-- Prove2me | Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport
-- name    : DSubmissionMultiscaleTransport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:32:56.595555+00:00
-- url     : https://prove2.me/theorems/e17eb63e-a760-59d6-8616-4d6c6199cd5e
-- title:
--   D module Submission.Multiscale.Transport
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_38.hex_c8.Def_DSubmissionMultiscaleColumnChart
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry

set_option autoImplicit false

/-! # From packed addresses to physical words

`FreeFrameEndpointEntry.original` lays out a packed address column by column.
In column `c`, the left half occupies bits `c·2H + [0, H)` (query bits, then
aux bits) and the right half the next `H` bits. A column map acting on the
pair of halves becomes a `ColumnChart.lift`; a per-column sign becomes a
`ColumnChart.signOf`. A partial Walsh entry whose picked bits are given by
positions within a half becomes the address-level entry. -/

namespace Multiscale.Transport
open OAI.PowerSaving.Binary Finset
open AdaptiveDFT.PairedWalshProduct (Address left right PackedHalf)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
noncomputable section

variable {m a f : ℕ}

abbrev HalfW (m a : ℕ) := Space (Fin m ⊕ Fin a)
abbrev Pair (m a : ℕ) := HalfW m a × HalfW m a

/-- Position of a half coordinate within a column. -/
def pos (m a : ℕ) (h : Bool) : Fin m ⊕ Fin a → Fin (2 * (m + a))
  | .inl k => ⟨k.val + (if h then m + a else 0), by split <;> omega⟩
  | .inr i => ⟨m + i.val + (if h then m + a else 0), by split <;> omega⟩

def splitFun (w : Bits (2 * (m + a))) : Pair m a := (w ∘ pos m a false, w ∘ pos m a true)

/-- Positions of both halves as one bijection. -/
def posEquiv (m a : ℕ) : (Fin m ⊕ Fin a) ⊕ (Fin m ⊕ Fin a) ≃ Fin (2 * (m + a)) :=
  ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (two_mul _).symm)

theorem posEquiv_inl (ω : Fin m ⊕ Fin a) : posEquiv m a (.inl ω) = pos m a false ω := by
  apply Fin.ext
  cases ω <;> simp [posEquiv, pos]

theorem posEquiv_inr (ω : Fin m ⊕ Fin a) : posEquiv m a (.inr ω) = pos m a true ω := by
  apply Fin.ext
  cases ω <;> simp [posEquiv, pos]

theorem splitFun_eq :
    (splitFun : Bits (2 * (m + a)) → Pair m a) =
      ((posEquiv m a).arrowCongr (Equiv.refl F)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _) := by
  funext w
  refine Prod.ext (funext fun ω => ?_) (funext fun ω => ?_)
  · simp [splitFun, Equiv.sumArrowEquivProdArrow, posEquiv_inl]
  · simp [splitFun, Equiv.sumArrowEquivProdArrow, posEquiv_inr]

/-- A column word as its two halves. -/
def colSplit : Bits (2 * (m + a)) ≃ Pair m a := Equiv.ofBijective splitFun (by
  rw [splitFun_eq]; exact Equiv.bijective _)

/-- The two halves of column `c` of an address. -/
def pairAt (x : Address (PackedHalf m a f)) (c : Fin f) : Pair m a :=
  (fun ω => left x (c, ω), fun ω => right x (c, ω))

/-- Apply a map to every column pair. -/
def colwise (g : Pair m a → Pair m a) (x : Address (PackedHalf m a f)) : Address (PackedHalf m a f) :=
  Sum.elim (fun k => (g (pairAt x k.1)).1 k.2) (fun k => (g (pairAt x k.1)).2 k.2)

/-- The column map on words. -/
def colMap (g : Pair m a ≃ Pair m a) : Bits (2 * (m + a)) ≃ Bits (2 * (m + a)) :=
  colSplit.trans (g.trans colSplit.symm)

/-- Bit positions of address coordinates. -/
def bitEquiv (m a f : ℕ) : PackedHalf m a f ⊕ PackedHalf m a f ≃ Fin (f * (2 * (m + a))) :=
  (Equiv.sumCongr (AdaptiveDFT.PackedWalshGauge.untag m a f) (AdaptiveDFT.PackedWalshGauge.untag m a f)).trans
    ((AdaptiveDFT.PackedWalshGauge.axis (m + a) f).trans (finCongr (mul_comm ..)))

theorem original_symm (x : Address (PackedHalf m a f)) (i : Fin (f * (2 * (m + a)))) :
    original m a f x i = x ((bitEquiv m a f).symm i) := rfl

theorem bitEquiv_inl (c : Fin f) (ω : Fin m ⊕ Fin a) :
    (bitEquiv m a f (.inl (c, ω))).val = c.val * (2 * (m + a)) + (pos m a false ω).val := by
  have h := AdaptiveDFT.PackedWalshGauge.axis_left (m + a) f c (finSumFinEquiv ω)
  simp only [bitEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finCongr_apply,
    Fin.val_cast, AdaptiveDFT.PackedWalshGauge.untag, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id_eq]
  rw [h]
  cases ω <;> simp [pos]

theorem bitEquiv_inr (c : Fin f) (ω : Fin m ⊕ Fin a) :
    (bitEquiv m a f (.inr (c, ω))).val = c.val * (2 * (m + a)) + (pos m a true ω).val := by
  have h := AdaptiveDFT.PackedWalshGauge.axis_right (m + a) f c (finSumFinEquiv ω)
  simp only [bitEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finCongr_apply,
    Fin.val_cast, AdaptiveDFT.PackedWalshGauge.untag, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id_eq]
  rw [h]
  cases ω <;> simp [pos] <;> omega

theorem original_at (x : Address (PackedHalf m a f)) (k : PackedHalf m a f ⊕ PackedHalf m a f)
    (i : Fin (f * (2 * (m + a)))) (h : i = bitEquiv m a f k) : original m a f x i = x k := by
  rw [original_symm, h, Equiv.symm_apply_apply]

theorem cols_split (y : Bits (f * (2 * (m + a)))) (c : Fin f) :
    colSplit (ColumnChart.cols f (2 * (m + a)) y c) =
      (fun ω => y (bitEquiv m a f (.inl (c, ω))), fun ω => y (bitEquiv m a f (.inr (c, ω)))) := by
  simp only [colSplit, Equiv.ofBijective_apply, splitFun, ColumnChart.cols, Equiv.coe_fn_mk]
  refine Prod.ext (funext fun ω => ?_) (funext fun ω => ?_)
  · simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [finProdFinEquiv_apply_val, bitEquiv_inl]
    ring
  · simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [finProdFinEquiv_apply_val, bitEquiv_inr]
    ring

theorem cols_original (x : Address (PackedHalf m a f)) (c : Fin f) :
    colSplit (ColumnChart.cols f (2 * (m + a)) (original m a f x) c) = pairAt x c := by
  rw [cols_split]
  simp only [original_symm, Equiv.symm_apply_apply]
  rfl

theorem lift_original (g : Pair m a ≃ Pair m a) (x : Address (PackedHalf m a f)) :
    ColumnChart.lift (f := f) (colMap g) (original m a f x) = original m a f (colwise g x) := by
  apply (ColumnChart.cols f (2 * (m + a))).injective
  funext c
  apply colSplit.injective
  simp only [ColumnChart.lift, Equiv.apply_symm_apply, colMap, Equiv.trans_apply, cols_original]
  refine Prod.ext (funext fun ω => ?_) (funext fun ω => ?_) <;> rfl

theorem signOf_original (s : Pair m a → F) (x : Address (PackedHalf m a f)) :
    ColumnChart.signOf (f := f) (s ∘ colSplit) (original m a f x) = ∑ c, s (pairAt x c) := by
  simp only [ColumnChart.signOf, Function.comp_apply, cols_original]

/-- The bit index of an address coordinate. -/
def bitIndex : PackedHalf m a f ⊕ PackedHalf m a f → ℕ
  | .inl (c, ω) => c.val * (2 * (m + a)) + (pos m a false ω).val
  | .inr (c, ω) => c.val * (2 * (m + a)) + (pos m a true ω).val

/-- Picked coordinates of an address, from picks within a half. -/
def pkAt (pk : Bool → Fin m ⊕ Fin a → Bool) : PackedHalf m a f ⊕ PackedHalf m a f → Bool
  | .inl (_, ω) => pk false ω
  | .inr (_, ω) => pk true ω

/-- The address-level partial Walsh entry along half positions picked by `pk`. -/
def entryAt (pk : Bool → Fin m ⊕ Fin a → Bool) (y x : Address (PackedHalf m a f)) : ℂ :=
  if ∀ k, pkAt pk k = false → x k = y k then
    sign (∑ k, if pkAt pk k then y k * x k else 0) else 0

theorem entry_original (pickBits : ℕ → Bool) (pk : Bool → Fin m ⊕ Fin a → Bool)
    (hp : ∀ k : PackedHalf m a f ⊕ PackedHalf m a f, pickBits (bitIndex k) = pkAt pk k)
    (y x : Address (PackedHalf m a f)) :
    AdaptiveDFT.BundleFiberSemantics.entry pickBits (original m a f y) (original m a f x) =
      entryAt pk y x := by
  have hv : ∀ k, (bitEquiv m a f k).val = bitIndex k := by
    rintro (⟨c, ω⟩ | ⟨c, ω⟩)
    · exact bitEquiv_inl c ω
    · exact bitEquiv_inr c ω
  have ho : ∀ (z : Address (PackedHalf m a f)) k, original m a f z (bitEquiv m a f k) = z k :=
    fun z k => original_at z k _ rfl
  unfold AdaptiveDFT.BundleFiberSemantics.entry entryAt
  have hall : (∀ i : Fin (f * (2 * (m + a))), pickBits i.val = false →
      original m a f x i = original m a f y i) ↔ ∀ k, pkAt pk k = false → x k = y k := by
    constructor
    · intro H k hk
      have := H (bitEquiv m a f k) (by rw [hv, hp]; exact hk)
      rwa [ho, ho] at this
    · intro H i hi
      obtain ⟨k, rfl⟩ := (bitEquiv m a f).surjective i
      rw [ho, ho]
      exact H k (by rw [← hp, ← hv]; exact hi)
  have hsum : (∑ i : Fin (f * (2 * (m + a))), if pickBits i.val then
      original m a f y i * original m a f x i else 0) =
      ∑ k, if pkAt pk k then y k * x k else 0 := by
    rw [← (bitEquiv m a f).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hv, hp, ho, ho]
  rw [if_congr hall (by rw [hsum]) rfl]

/-- Periodic picks: a predicate on the position within a column. -/
theorem periodic_pick (pickCol : ℕ → Bool) (pk : Bool → Fin m ⊕ Fin a → Bool)
    (hcol : ∀ h ω, pickCol (pos m a h ω).val = pk h ω)
    (k : PackedHalf m a f ⊕ PackedHalf m a f) :
    pickCol (bitIndex k % (2 * (m + a))) = pkAt pk k := by
  rcases k with ⟨c, ω⟩ | ⟨c, ω⟩
  · simp only [bitIndex, pkAt]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (pos m a false ω).isLt, hcol]
  · simp only [bitIndex, pkAt]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (pos m a true ω).isLt, hcol]

end
end Multiscale.Transport


