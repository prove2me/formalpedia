-- Prove2me | Definitions.hex_08.hex_37.Def_DSubmissionMultiscalePlanStageSpectraValue
-- name    : DSubmissionMultiscalePlanStageSpectraValue
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:28:44.539049+00:00
-- url     : https://prove2.me/theorems/08373607-4e4c-5817-973b-feaffec4c81b
-- title:
--   D module Submission.Multiscale.PlanStageSpectraValue
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_54.hex_de.Def_DSubmissionMultiscalePlanStageSpectraKernel
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_98.hex_b8.Def_DSubmissionAdaptiveNativeAdaptiveLinearCover
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false

/-! # The spectrum values as Walsh transforms of numeric tapes (work item C2, helper)

* `P_eq`: the charged mask value `P D` is `2^{-(L-1)}` times the entry `idxN (maskCode D)` of
  the Walsh transform `chosenSpec` of the chosen-set indicator tape `chosenTape` (one global
  `L`-bit butterfly; `idxN` is the high-bit-first index of the indicator of `D`);
* `spectrum_eq`: for a key `σ`, the Walsh transform of the mask tape
  `maskTape x = if supBad + blkBad = 0 then -P(D) else 0` at `l < 2^ell` is
  `walsh (maskOf σ) (unpackLocal ell l)`. -/

namespace Multiscale.PlanStageSpectra
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.ChartDigits (wbit)
open AdaptiveDFT AdaptiveDFT.AdaptiveLinearCover AdaptiveDFT.AdaptiveSignedRoutingRAM.Butterfly
noncomputable section

/-! ## Numeric chosen sets -/

/-- `1` if `a < b`, else `0`. -/
def ltW (a b : ℕ) : ℕ := if a < b then 1 else 0

/-- Weight of the set of high-bit-first bits of `x`. -/
def omN (L x : ℕ) (rr : ℕ → ℕ) : ℕ := ∑ p ∈ range L, wbit x (L - 1 - p) * rr p

/-- Total weight. -/
def totN (L : ℕ) (rr : ℕ → ℕ) : ℕ := ∑ p ∈ range L, rr p

/-- The chosen-set test as a word (`1` = chosen). -/
def chosenW (L pz x : ℕ) (rr : ℕ → ℕ) : ℕ :=
  ltW (2 * omN L x rr) (totN L rr) +
    (1 - ltW (2 * omN L x rr) (totN L rr)) * (1 - ltW (totN L rr) (2 * omN L x rr)) *
      wbit x (L - 1 - pz)

/-- The chosen-set indicator tape, indexed by high-bit-first words. -/
def chosenTape (L pz : ℕ) (rr : ℕ → ℕ) : Tape ℂ :=
  Tape.tab (2 ^ L) fun x => if chosenW L pz x rr = 0 then 0 else 1

/-- Its Walsh transform (the direct butterfly). -/
def chosenSpec (L pz : ℕ) (rr : ℕ → ℕ) : Tape ℂ := iterLayers 1 (chosenTape L pz rr) L

/-- High-bit-first index of the indicator of the mask `dm`. -/
def idxN (L dm : ℕ) : ℕ := ∑ p ∈ range L, wbit dm p * 2 ^ (L - 1 - p)

/-! ## Bijection between bit strings and position sets -/

/-- Support of a bit string. -/
def supp {L : ℕ} (u : Bits (Fin L)) : Finset (Fin L) := univ.filter fun p => u p ≠ 0

/-- Indicator of a position set. -/
def ind {L : ℕ} (D : Finset (Fin L)) : Bits (Fin L) := fun p => if p ∈ D then 1 else 0

theorem bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

theorem supp_bijective (L : ℕ) : Function.Bijective (supp (L := L)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨ind, fun u => ?_, fun D => ?_⟩
  · funext p
    simp only [ind, supp, mem_filter, mem_univ, true_and]
    rcases bit_cases (u p) with h | h <;> simp [h]
  · ext p
    simp [ind, supp]

theorem pack_eq_sum (n : ℕ) (u : Bits (Fin n)) :
    FlatLabelConvolutionRAM.pack n u = ∑ i : Fin n, (u i).val * 2 ^ (n - 1 - i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [FlatLabelConvolutionRAM.pack, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Fin.tail]
    congr 1
    · rcases bit_cases (u 0) with h | h <;> simp [h] <;> rfl
    · refine Fintype.sum_congr _ _ fun i => ?_
      congr 2; omega

theorem idxN_eq {L : ℕ} (D : Finset (Fin L)) :
    idxN L (PlannerSpec.maskCode D) = FlatLabelConvolutionRAM.pack L (ind D) := by
  rw [pack_eq_sum, idxN, ← Fin.sum_univ_eq_sum_range (fun p => wbit (PlannerSpec.maskCode D) p *
    2 ^ (L - 1 - p))]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [wbit_maskCode]
  simp only [ind]
  split_ifs <;> rfl

theorem chosenW_pack {S : Shape} (rr : ℕ → ℕ) (hr : ∀ p (h : p < S.L), rr p = S.r ⟨p, h⟩)
    (u : Bits (Fin S.L)) :
    chosenW S.L S.p₀.val (FlatLabelConvolutionRAM.pack S.L u) rr =
      if ChargedMask.Chosen S.r S.p₀ (supp u) then 1 else 0 := by
  have hom : omN S.L (FlatLabelConvolutionRAM.pack S.L u) rr = ChargedMask.omega S.r (supp u) := by
    unfold omN ChargedMask.omega supp
    rw [← Fin.sum_univ_eq_sum_range (fun p => wbit (FlatLabelConvolutionRAM.pack S.L u) (S.L - 1 - p) * rr p),
      sum_filter]
    refine Fintype.sum_congr _ _ fun p => ?_
    rw [pack_wbit, hr p.val p.isLt]
    rcases bit_cases (u p) with h | h
    · simp [h]
    · simp only [h, ne_eq, one_ne_zero, not_false_eq_true, if_true]
      exact one_mul _
  have htot : totN S.L rr = ChargedMask.omega S.r univ := by
    unfold totN ChargedMask.omega
    rw [← Fin.sum_univ_eq_sum_range rr]
    exact Fintype.sum_congr _ _ fun p => hr p.val p.isLt
  have hp : wbit (FlatLabelConvolutionRAM.pack S.L u) (S.L - 1 - S.p₀.val) =
      if S.p₀ ∈ supp u then 1 else 0 := by
    rw [pack_wbit]
    simp only [supp, mem_filter, mem_univ, true_and]
    rcases bit_cases (u S.p₀) with h | h <;> simp [h] <;> rfl
  unfold chosenW ltW ChargedMask.Chosen
  rw [hom, htot, hp]
  by_cases h1 : 2 * ChargedMask.omega S.r (supp u) < ChargedMask.omega S.r univ <;>
    by_cases h2 : ChargedMask.omega S.r univ < 2 * ChargedMask.omega S.r (supp u) <;>
    by_cases h4 : 2 * ChargedMask.omega S.r (supp u) = ChargedMask.omega S.r univ <;>
    by_cases h3 : S.p₀ ∈ supp u <;> simp [h1, h2, h3, h4] <;> omega

/-! ## The charged mask value -/

theorem sign_dot_ind {L : ℕ} (D : Finset (Fin L)) (u : Bits (Fin L)) :
    AdaptiveLinearCover.sign (AdaptiveLinearCover.dot (ind D) u) = (-1 : ℂ) ^ (supp u ∩ D).card := by
  have hd : AdaptiveLinearCover.dot (ind D) u = (((supp u ∩ D).card : ℕ) : ZMod 2) := by
    have h1 : ∀ i, (ind D i) * u i = if i ∈ supp u ∩ D then 1 else 0 := fun i => by
      simp only [ind, supp, mem_inter, mem_filter, mem_univ, true_and]
      rcases bit_cases (u i) with h | h <;> by_cases hi : i ∈ D <;> simp [h, hi]
    unfold AdaptiveLinearCover.dot
    rw [Fintype.sum_congr _ _ h1, sum_boole, filter_mem_eq_inter, univ_inter]
  rw [hd]
  unfold AdaptiveLinearCover.sign
  rcases Nat.even_or_odd (supp u ∩ D).card with he | ho
  · rw [he.neg_one_pow, if_pos]
    exact (ZMod.natCast_eq_zero_iff_even).2 he
  · rw [ho.neg_one_pow, if_neg]
    intro h0
    exact Nat.not_even_iff_odd.2 ho ((ZMod.natCast_eq_zero_iff_even).1 h0)

theorem chosenTape_len (L pz : ℕ) (rr : ℕ → ℕ) : (chosenTape L pz rr).len = 2 ^ L * 1 := by
  rw [mul_one]; rfl

theorem P_eq (S : Shape) (rr : ℕ → ℕ) (hr : ∀ p (h : p < S.L), rr p = S.r ⟨p, h⟩)
    (D : Finset (Fin S.L)) :
    ((ChargedMask.P S.r S.p₀ D : ℚ) : ℂ) =
      ((2 : ℂ) ^ (S.L - 1))⁻¹ * (chosenSpec S.L S.p₀.val rr).look (idxN S.L (PlannerSpec.maskCode D)) 0 := by
  unfold chosenSpec
  rw [idxN_eq, ← Nat.mul_one (FlatLabelConvolutionRAM.pack S.L (ind D)), ← Nat.add_zero (_ * 1),
    FlatLabelConvolutionRAM.flat_walsh S.L 1 _ (chosenTape_len _ _ _) 0 (by norm_num)]
  unfold ChargedMask.P walsh chi ChargedMask.chi ChargedMask.chosen
  push_cast
  rw [inv_pow]
  congr 1
  rw [sum_filter]
  refine (Fintype.sum_bijective supp (supp_bijective S.L) _ _ fun u => ?_).symm
  have hl := FlatLabelConvolutionRAM.pack_lt S.L u
  simp only [Nat.mul_one, Nat.add_zero, chosenTape, Tape.look_tab, hl, ite_true, chosenW_pack rr hr]
  rw [sign_dot_ind]
  by_cases hc : ChargedMask.Chosen S.r S.p₀ (supp u) <;> simp [hc]

/-! ## The spectrum of one key -/

/-- The mask tape of a key: `coef` on the kernel, zero elsewhere. -/
def maskTape (L d dm ell : ℕ) (rr oo bb dd kk ff : ℕ → ℕ) (F : ℕ → Tape ℕ) (coef : ℂ) : Tape ℂ :=
  Tape.tab (2 ^ ell) fun x =>
    if supBad L dm ell x rr dd kk + blkBad L d dm ell x rr oo bb dd kk ff F = 0 then coef else 0

section Spectrum
variable {S : Shape} (B : S.Banks) (σ : S.Key)
  (rr oo bb dd ff : ℕ → ℕ) (F : ℕ → Tape ℕ)
  (hr : ∀ p (h : p < S.L), rr p = S.r ⟨p, h⟩) (ho : ∀ p (h : p < S.L), oo p = S.off ⟨p, h⟩)
  (hb : ∀ p (h : p < S.L), bb p = S.blk ⟨p, h⟩) (hd : ∀ p (h : p < S.L), dd p = S.dOff σ ⟨p, h⟩)
  (hF : ∀ i < S.d, F i = PlanCanList.ofList 0 ((B.forms i (σ.local i).card).map S.labelCode))
  (hf : ∀ i (h : i < S.d), ff i = σ.form ⟨i, h⟩) (kk : ℕ → ℕ)
  (hk : ∀ p (h : p < S.L), kk p = (bits (S.r ⟨p, h⟩)).loc ((B.keyColouring σ).form ⟨p, h⟩))
include hr ho hb hd hF hf hk

theorem maskTape_pack (u : Bits (Fin (S.ell σ))) :
    (maskTape S.L S.d (PlannerSpec.maskCode σ.D) (S.ell σ) rr oo bb dd kk ff F
        (-((ChargedMask.P S.r S.p₀ σ.D : ℚ) : ℂ))).look (FlatLabelConvolutionRAM.pack _ u * 1 + 0) 0 =
      S.maskOf B σ u := by
  have hx := FlatLabelConvolutionRAM.pack_lt _ u
  simp only [Nat.mul_one, Nat.add_zero, maskTape, Tape.look_tab, hx, if_true, Shape.maskOf]
  have hK := kernel_iff B σ rr oo bb dd ff F hr ho hb hd hF hf kk hk _ hx
  rw [unpack_pack] at hK
  by_cases h : B.Kernel σ (S.diffLabel B σ u)
  · rw [if_pos h, if_pos (by have := hK.1 h; omega)]
  · rw [if_neg h, if_neg (by intro h0; exact h (hK.2 ⟨by omega, by omega⟩))]

theorem spectrum_eq (l : ℕ) (hl : l < 2 ^ S.ell σ) :
    (iterLayers 1 (maskTape S.L S.d (PlannerSpec.maskCode σ.D) (S.ell σ) rr oo bb dd kk ff F
        (-((ChargedMask.P S.r S.p₀ σ.D : ℚ) : ℂ))) (S.ell σ)).look l 0 =
      walsh (S.maskOf B σ) (Shape.unpackLocal (S.ell σ) l) := by
  have hlen : (maskTape S.L S.d (PlannerSpec.maskCode σ.D) (S.ell σ) rr oo bb dd kk ff F
      (-((ChargedMask.P S.r S.p₀ σ.D : ℚ) : ℂ))).len = 2 ^ S.ell σ * 1 := by rw [mul_one]; rfl
  have h := FlatLabelConvolutionRAM.flat_walsh (S.ell σ) 1 _ hlen 0 (by norm_num)
    (Shape.unpackLocal (S.ell σ) l)
  rw [pack_unpack _ _ hl, Nat.mul_one, Nat.add_zero] at h
  rw [h]
  congr 1
  funext u
  exact maskTape_pack B σ rr oo bb dd ff F hr ho hb hd hF hf kk hk u

end Spectrum

end
end Multiscale.PlanStageSpectra


