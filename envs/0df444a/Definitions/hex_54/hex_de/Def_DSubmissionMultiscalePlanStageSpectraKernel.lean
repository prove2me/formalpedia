-- Prove2me | Definitions.hex_54.hex_de.Def_DSubmissionMultiscalePlanStageSpectraKernel
-- name    : DSubmissionMultiscalePlanStageSpectraKernel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:28:03.270851+00:00
-- url     : https://prove2.me/theorems/54deb898-bc31-5b13-9d84-5b9b362a5aee
-- title:
--   D module Submission.Multiscale.PlanStageSpectraKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_8a.hex_21.Def_DSubmissionMultiscalePlanStageSpectraBits
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_98.hex_b8.Def_DSubmissionAdaptiveNativeAdaptiveLinearCover
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false

/-! # Numeric decision of the difference kernel (work item C2, helper)

`kernel_iff`: for a key `σ` and a local word `x < 2^ell`, the kernel test
`B.Kernel σ (diffLabel B σ (unpackLocal ell x))` (support exactly `D`, and in every block the
key's form index is the first separating one) is decided by two word sums,
`supBad = 0 ∧ blkBad = 0`, over the numeric tables `r, off, blk, dOff`, the key's form letter
codes `kk`, the mask code of `D`, the key's form indices and the bank tapes of form label codes.

The letters of `diffLabel` are in coset coordinates (`Coset.ins ℓ 1`): `dbitN` is bit `i` of
`ins ℓ 1 (part σ z p)` in terms of the high-bit-first local word `x` and the letter code `kk p`
of `ℓ` (`pivN` = `Coset.pivot`, `sN` = `Coset.spread`, `corN` = the pivot bit). These are the
formulas the spectra RAM evaluates. -/

namespace Multiscale.PlanStageSpectra
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.ChartDigits (wbit wbit_lt)
open AdaptiveDFT AdaptiveDFT.AdaptiveLinearCover
noncomputable section

/-! ## The numeric formulas -/

/-- Local bit `dO + b` of the high-bit-first local word `x` of width `ell`. -/
def lbitN (x ell dO b : ℕ) : ℕ := wbit x (ell - 1 - (dO + b))

/-- `Coset.get` of the coordinates of a position (offset `dO`, letter width `rp`). -/
def gN (x ell dO rp k : ℕ) : ℕ := if k < rp - 1 then lbitN x ell dO k else 0

/-- `Coset.spread j` of the coordinates. -/
def sN (x ell dO rp j i : ℕ) : ℕ :=
  if i = j then 0 else if i < j then gN x ell dO rp i else gN x ell dO rp (i - 1)

/-- `Coset.pivot` of the letter with code `fc`. -/
def pivN (fc rp : ℕ) : ℕ := ((List.range rp).find? fun i => wbit fc i == 1).getD 0

/-- The pivot bit `1 + dot ℓ (spread …)`. -/
def corN (fc x ell dO rp : ℕ) : ℕ :=
  (1 + ∑ i ∈ range rp, wbit fc i * sN x ell dO rp (pivN fc rp) i) % 2

/-- Bit `i` of the difference letter `Coset.ins ℓ 1 (part …)`. -/
def dbitN (fc x ell dO rp i : ℕ) : ℕ :=
  if i = pivN fc rp then corN fc x ell dO rp else sN x ell dO rp (pivN fc rp) i

/-- Number of set bits of the difference letter. -/
def nzN (fc x ell dO rp : ℕ) : ℕ := ∑ b ∈ range rp, dbitN fc x ell dO rp b

/-- Parity of the dot product of the form letter at `oO` in `code` and the difference letter. -/
def dotN (code fc x ell dO oO rp : ℕ) : ℕ :=
  (∑ b ∈ range rp, wbit code (oO + b) * dbitN fc x ell dO rp b) % 2

/-- Positions of `D` (mask `dm`) with a zero difference letter. -/
def supBad (L dm ell x : ℕ) (rr dd kk : ℕ → ℕ) : ℕ :=
  ∑ p ∈ range L, wbit dm p * (if nzN (kk p) x ell (dd p) (rr p) = 0 then 1 else 0)

/-- Positions of `D` in block `i` where the form `code` does not separate. -/
def sepBad (L dm ell x i code : ℕ) (rr oo bb dd kk : ℕ → ℕ) : ℕ :=
  ∑ p ∈ range L, (if bb p = i then 1 else 0) * wbit dm p *
    (if dotN code (kk p) x ell (dd p) (oo p) (rr p) = 1 then 0 else 1)

/-- The first separating form index of block `i` in the bank tape `F` (`F.len` if none). -/
def hitN (L dm ell x i : ℕ) (rr oo bb dd kk : ℕ → ℕ) (F : Tape ℕ) : ℕ :=
  ((List.range F.len).find? fun j => sepBad L dm ell x i (F.look j 0) rr oo bb dd kk == 0).getD F.len

/-- Blocks whose first separating index is not the key's form index `ff i`. -/
def blkBad (L d dm ell x : ℕ) (rr oo bb dd kk ff : ℕ → ℕ) (F : ℕ → Tape ℕ) : ℕ :=
  ∑ i ∈ range d, if hitN L dm ell x i rr oo bb dd kk (F i) = ff i ∧ ff i < (F i).len then 0 else 1

/-! ## Coset letters in numbers -/

theorem letter_wbit {r : ℕ} (ℓ : Bits r) (i : Fin r) : wbit ((bits r).loc ℓ) i.val = (ℓ i).val :=
  Binary.bits_div r ℓ i

theorem pivot_eq {r : ℕ} (ℓ : Space (Fin r)) : Coset.pivot ℓ = pivN ((bits r).loc ℓ) r := by
  unfold Coset.pivot pivN
  rw [← List.map_coe_finRange_eq_range, List.find?_map]
  congr 2
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [letter_wbit ℓ i]
  generalize ℓ i = z
  revert z; decide

/-! ## Facts about the local layout -/

variable {S : Shape} (B : S.Banks) (σ : S.Key)

theorem dOff_add_le (p : Fin S.L) (hp : p ∈ σ.D) : S.dOff σ p + (S.r p - 1) ≤ S.ell σ := by
  unfold Shape.dOff Shape.ell
  rw [add_comm, ← sum_insert (f := fun q => S.r q - 1) (s := σ.D.filter (fun q => q < p)) (a := p) (by simp)]
  exact sum_le_sum_of_subset (fun q hq => by
    rw [mem_insert, mem_filter] at hq
    rcases hq with rfl | ⟨h, _⟩
    · exact hp
    · exact h)

theorem part_val (x : ℕ) (hx : x < 2 ^ S.ell σ) (p : Fin S.L) (hp : p ∈ σ.D) (i : Fin (S.r p - 1)) :
    (S.part σ (Shape.unpackLocal (S.ell σ) x) p i).val = lbitN x (S.ell σ) (S.dOff σ p) i.val := by
  have hlt : S.dOff σ p + i.val < S.ell σ := by have := dOff_add_le σ p hp; omega
  simp only [Shape.part, hlt, ↓reduceDIte]
  exact unpack_val _ x hx ⟨_, hlt⟩

theorem get_val (x : ℕ) (hx : x < 2 ^ S.ell σ) (p : Fin S.L) (hp : p ∈ σ.D) (k : ℕ) :
    (Coset.get (S.part σ (Shape.unpackLocal (S.ell σ) x) p) k).val =
      gN x (S.ell σ) (S.dOff σ p) (S.r p) k := by
  unfold Coset.get gN
  split_ifs with h
  · exact part_val σ x hx p hp ⟨k, h⟩
  · rfl

theorem spread_val (x : ℕ) (hx : x < 2 ^ S.ell σ) (p : Fin S.L) (hp : p ∈ σ.D) (j : ℕ)
    (i : Fin (S.r p)) :
    (Coset.spread j (S.part σ (Shape.unpackLocal (S.ell σ) x) p) i).val =
      sN x (S.ell σ) (S.dOff σ p) (S.r p) j i.val := by
  simp only [Coset.spread, sN]
  split_ifs
  · rfl
  · exact get_val σ x hx p hp _
  · exact get_val σ x hx p hp _

/-- Letter bits of the difference label of `unpackLocal ell x`, on `D`. -/
theorem diff_bit (x : ℕ) (hx : x < 2 ^ S.ell σ) (p : Fin S.L) (kc : ℕ)
    (hkc : kc = (bits (S.r p)).loc ((B.keyColouring σ).form p)) (hp : p ∈ σ.D) (b : Fin (S.r p)) :
    (S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p b).val =
      dbitN kc x (S.ell σ) (S.dOff σ p) (S.r p) b.val := by
  subst hkc
  simp only [Shape.diffLabel, hp, ↓reduceIte]
  unfold Coset.ins dbitN corN
  rw [← pivot_eq]
  split_ifs with h
  · have hd : (Binary.dot ((B.keyColouring σ).form p)
        (Coset.spread (Coset.pivot ((B.keyColouring σ).form p))
          (S.part σ (Shape.unpackLocal (S.ell σ) x) p))).val =
        (∑ i ∈ range (S.r p), wbit ((bits (S.r p)).loc ((B.keyColouring σ).form p)) i *
          sN x (S.ell σ) (S.dOff σ p) (S.r p) (Coset.pivot ((B.keyColouring σ).form p)) i) % 2 := by
      unfold Binary.dot
      have he : ∀ i : Fin (S.r p), (B.keyColouring σ).form p i *
          Coset.spread (Coset.pivot ((B.keyColouring σ).form p))
            (S.part σ (Shape.unpackLocal (S.ell σ) x) p) i =
          ((((B.keyColouring σ).form p i).val : ℕ) : F) *
            Coset.spread (Coset.pivot ((B.keyColouring σ).form p))
              (S.part σ (Shape.unpackLocal (S.ell σ) x) p) i := fun i => by
        rw [ZMod.natCast_zmod_val]
      rw [Fintype.sum_congr _ _ he, ChartDigits.val_lin]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => wbit ((bits (S.r p)).loc ((B.keyColouring σ).form p)) i *
        sN x (S.ell σ) (S.dOff σ p) (S.r p) (Coset.pivot ((B.keyColouring σ).form p)) i)]
      refine Fintype.sum_congr _ _ fun i => ?_
      rw [spread_val σ x hx p hp, letter_wbit]
    rw [ZMod.val_add, hd, show (1 : F).val = 1 from rfl, Nat.add_mod_mod]
  · exact spread_val σ x hx p hp _ b

theorem diff_off (x : ℕ) (p : Fin S.L) (hp : p ∉ σ.D) :
    S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p = 0 := by
  simp [Shape.diffLabel, hp]

theorem diff_ne (x : ℕ) (hx : x < 2 ^ S.ell σ) (p : Fin S.L) (kc : ℕ)
    (hkc : kc = (bits (S.r p)).loc ((B.keyColouring σ).form p)) :
    S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p ≠ 0 ↔
      p ∈ σ.D ∧ nzN kc x (S.ell σ) (S.dOff σ p) (S.r p) ≠ 0 := by
  by_cases hp : p ∈ σ.D
  · have hval (b : Fin (S.r p)) := diff_bit B σ x hx p kc hkc hp b
    simp only [hp, true_and]
    constructor
    · intro h hz
      apply h
      funext b
      have := (sum_eq_zero_iff.1 hz) b.val (mem_range.2 b.isLt)
      rw [← hval] at this
      rw [Pi.zero_apply]
      exact (ZMod.val_eq_zero _).1 this
    · intro hnz h0
      apply hnz
      refine sum_eq_zero fun b hb => ?_
      have := hval ⟨b, mem_range.1 hb⟩
      rw [h0] at this
      simpa using this.symm
  · simp only [hp, false_and, iff_false, not_not]
    exact diff_off B σ x p hp

theorem dot_iff (x : ℕ) (hx : x < 2 ^ S.ell σ) (ℓ : ∀ p : Fin S.L, S.Letter p) (p : Fin S.L)
    (kc : ℕ) (hkc : kc = (bits (S.r p)).loc ((B.keyColouring σ).form p)) (hp : p ∈ σ.D) :
    Binary.dot (ℓ p) (S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p) = 1 ↔
      dotN (S.labelCode ℓ) kc x (S.ell σ) (S.dOff σ p) (S.off p) (S.r p) = 1 := by
  have hv : (Binary.dot (ℓ p) (S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p)).val =
      dotN (S.labelCode ℓ) kc x (S.ell σ) (S.dOff σ p) (S.off p) (S.r p) := by
    unfold Binary.dot dotN
    have he : ∀ b : Fin (S.r p), ℓ p b * S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p b =
        (((ℓ p b).val : ℕ) : F) * S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p b := fun b => by
      rw [ZMod.natCast_zmod_val]
    rw [Fintype.sum_congr _ _ he, ChartDigits.val_lin]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun b => wbit (S.labelCode ℓ) (S.off p + b) *
      dbitN kc x (S.ell σ) (S.dOff σ p) (S.r p) b)]
    refine Fintype.sum_congr _ _ fun b => ?_
    rw [diff_bit B σ x hx p kc hkc hp, labelCode_bit]
  rw [← hv]
  generalize Binary.dot (ℓ p) (S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p) = z
  revert z; decide

/-! ## The kernel decision -/

section Decide
variable (rr oo bb dd ff : ℕ → ℕ) (F : ℕ → Tape ℕ)
  (hr : ∀ p (h : p < S.L), rr p = S.r ⟨p, h⟩) (ho : ∀ p (h : p < S.L), oo p = S.off ⟨p, h⟩)
  (hb : ∀ p (h : p < S.L), bb p = S.blk ⟨p, h⟩) (hd : ∀ p (h : p < S.L), dd p = S.dOff σ ⟨p, h⟩)
  (hF : ∀ i < S.d, F i = PlanCanList.ofList 0 ((B.forms i (σ.local i).card).map S.labelCode))
  (hf : ∀ i (h : i < S.d), ff i = σ.form ⟨i, h⟩) (kk : ℕ → ℕ)
  (hk : ∀ p (h : p < S.L), kk p = (bits (S.r ⟨p, h⟩)).loc ((B.keyColouring σ).form ⟨p, h⟩))
include hr hd hk

theorem supBad_iff (x : ℕ) (hx : x < 2 ^ S.ell σ) :
    (∀ p, p ∈ σ.D ↔ S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p ≠ 0) ↔
      supBad S.L (PlannerSpec.maskCode σ.D) (S.ell σ) x rr dd kk = 0 := by
  unfold supBad
  rw [sum_eq_zero_iff]
  constructor
  · intro h p hp
    have hp' := mem_range.1 hp
    have hw := wbit_maskCode σ.D ⟨p, hp'⟩
    simp only at hw
    rw [hw, hr p hp', hd p hp']
    split_ifs with hm hz
    · exact absurd hz ((diff_ne B σ x hx ⟨p, hp'⟩ (kk p) (hk p hp')).1 ((h _).1 hm)).2
    all_goals simp
  · intro h p
    have hw := wbit_maskCode σ.D p
    have := h p.val (mem_range.2 p.isLt)
    rw [hw, hr p.val p.isLt, hd p.val p.isLt] at this
    rw [diff_ne B σ x hx p (kk p.val) (hk p.val p.isLt)]
    constructor
    · intro hm
      refine ⟨hm, fun hz => ?_⟩
      simp [hm, hz] at this
    · exact fun h => h.1

include hb ho in
theorem sepBad_iff (x : ℕ) (hx : x < 2 ^ S.ell σ) (i : ℕ) (ℓ : ∀ p : Fin S.L, S.Letter p) :
    (∀ p ∈ σ.local i, Binary.dot (ℓ p) (S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p) = 1) ↔
      sepBad S.L (PlannerSpec.maskCode σ.D) (S.ell σ) x i (S.labelCode ℓ) rr oo bb dd kk = 0 := by
  unfold sepBad
  rw [sum_eq_zero_iff]
  constructor
  · intro h p hp
    have hp' := mem_range.1 hp
    rw [wbit_maskCode σ.D ⟨p, hp'⟩, hr p hp', ho p hp', hb p hp', hd p hp']
    by_cases hm : (⟨p, hp'⟩ : Fin S.L) ∈ σ.D
    · by_cases hbi : S.blk ⟨p, hp'⟩ = i
      · have hloc : (⟨p, hp'⟩ : Fin S.L) ∈ σ.local i := by
          simp [Shape.Key.local, Shape.block, hm, hbi]
        rw [if_pos ((dot_iff B σ x hx ℓ _ (kk p) (hk p hp') hm).1 (h _ hloc))]; simp
      · simp [hbi]
    · simp [hm]
  · intro h p hp
    simp only [Shape.Key.local, Shape.block, mem_inter, mem_filter, mem_univ, true_and] at hp
    have := h p.val (mem_range.2 p.isLt)
    rw [wbit_maskCode σ.D p, hr p.val p.isLt, ho p.val p.isLt, hb p.val p.isLt,
      hd p.val p.isLt] at this
    simp only [Fin.eta, if_pos hp.1, if_pos hp.2, one_mul] at this
    refine (dot_iff B σ x hx ℓ p (kk p.val) (hk p.val p.isLt) hp.1).2 ?_
    by_contra h1
    rw [if_neg h1] at this
    exact one_ne_zero this

omit hr hd hk in
theorem find?_range_congr (n : ℕ) (P Q : ℕ → Bool) (h : ∀ j < n, P j = Q j) :
    (List.range n).find? P = (List.range n).find? Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.find?_append, List.find?_append,
      ih fun j hj => h j (by omega)]
    simp only [List.find?_singleton, h n (by omega)]

omit hr hd hk in
theorem find?_eq_some_iff (n f : ℕ) (P : ℕ → Bool) :
    (List.range n).find? P = some f ↔ ((List.range n).find? P).getD n = f ∧ f < n := by
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, List.mem_range.1 (List.mem_of_find?_eq_some h)⟩
  · intro ⟨h1, h2⟩
    cases hc : (List.range n).find? P with
    | none => rw [hc] at h1; simp at h1; omega
    | some g => rw [hc] at h1; simp at h1; rw [h1]

include hb ho hF in
theorem block_iff (x : ℕ) (hx : x < 2 ^ S.ell σ) (i : ℕ) (hi : i < S.d) (f : ℕ) :
    (B.forms i (σ.local i).card).findIdx?
        (fun ℓ => decide (∀ p ∈ σ.local i, Binary.dot (ℓ p) (S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x) p) = 1)) =
      some f ↔
      hitN S.L (PlannerSpec.maskCode σ.D) (S.ell σ) x i rr oo bb dd kk (F i) = f ∧ f < (F i).len := by
  rw [PlanCanList.findIdx?_eq_find?_range _ _ 0]
  have hlen : (F i).len = (B.forms i (σ.local i).card).length := by
    rw [hF i hi, PlanCanList.ofList_len, List.length_map]
  unfold hitN
  rw [hlen, find?_range_congr _ _ (Q := fun j => sepBad S.L (PlannerSpec.maskCode σ.D) (S.ell σ) x i
    ((F i).look j 0) rr oo bb dd kk == 0), find?_eq_some_iff]
  intro j hj
  have hlook : (F i).look j 0 = S.labelCode ((B.forms i (σ.local i).card).getD j 0) := by
    rw [hF i hi, PlanCanList.ofList_look, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getD_eq_getElem _ _ hj, List.getElem_map]
  rw [hlook]
  simp only [sepBad_iff B σ rr oo bb dd hr ho hb hd kk hk x hx i]
  generalize sepBad _ _ _ _ _ _ _ _ _ _ _ = z
  cases z <;> rfl

include hb ho hF hf in
/-- **Kernel decision.** -/
theorem kernel_iff (x : ℕ) (hx : x < 2 ^ S.ell σ) :
    B.Kernel σ (S.diffLabel B σ (Shape.unpackLocal (S.ell σ) x)) ↔
      supBad S.L (PlannerSpec.maskCode σ.D) (S.ell σ) x rr dd kk = 0 ∧
        blkBad S.L S.d (PlannerSpec.maskCode σ.D) (S.ell σ) x rr oo bb dd kk ff F = 0 := by
  unfold Shape.Banks.Kernel
  rw [supBad_iff B σ rr dd hr hd kk hk x hx]
  refine and_congr Iff.rfl ?_
  unfold blkBad
  rw [sum_eq_zero_iff]
  constructor
  · intro h i hi
    have hi' := mem_range.1 hi
    have := (block_iff B σ rr oo bb dd F hr ho hb hd hF kk hk x hx i hi' (σ.form ⟨i, hi'⟩)).1 (h ⟨i, hi'⟩)
    rw [hf i hi', if_pos this]
  · intro h i
    have := h i.val (mem_range.2 i.isLt)
    rw [hf i.val i.isLt] at this
    refine (block_iff B σ rr oo bb dd F hr ho hb hd hF kk hk x hx i.val i.isLt _).2 ?_
    by_contra h1
    rw [if_neg h1] at this
    exact one_ne_zero this

end Decide

end
end Multiscale.PlanStageSpectra


