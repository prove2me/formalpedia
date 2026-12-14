-- Prove2me | Definitions.hex_33.hex_34.Def_DSubmissionCubeCountingLabels
-- name    : DSubmissionCubeCountingLabels
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:25:22.922769+00:00
-- url     : https://prove2.me/theorems/3334881b-74c9-5eb3-a780-5fb244e1fe42
-- title:
--   D module Submission.Cube.CountingLabels
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_2b.hex_d8.Def_DSubmissionMultiscaleFreeVolume
import Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
import Definitions.hex_43.hex_0d.Def_DSubmissionMultiscaleEndpointPlain2
import Definitions.hex_43.hex_20.Def_DSubmissionMultiscaleRectangleAction
import Definitions.hex_2b.hex_dc.Def_DSubmissionMultiscaleCountingLabels
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_7d.hex_86.Def_DSubmissionAdaptiveEnvelopeLocalKernel
import Definitions.hex_c9.hex_21.Def_DSubmissionMultiscaleLabels2
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Label-layer counting at the cube width plan

Port of the concrete sections of `Multiscale/CountingLabels.lean` and `Multiscale/FreeVolume.lean`
(credit to the authors of those files) to the cube shape `Cube.WidthPlan.shape k`, whose alphabet
is the multiscale one at the cube `β` (`Cube.Policy.beta`). The generic lemmas (`sum_cnt`,
`prod_indep`, `cnt_local`, `level_length_eq`, `chargedGroups_length_sharp`, `freeVol_le`) are
used unchanged. Results, with `P = poly k = L + 2β + 4` and `W = 2^labelBits`:
* `level_sq_le`: `|level (i+1)|² · (Ab_i + 1) ≤ (W · P^(7(i+1)+1) · 2^β)²` (the weight form);
* `level_le`: `|level ok j| ≤ W · P^(7d) · 17^L` for `j ≤ d` (the work form);
* `NG_sq_m_le`: `|chargedGroups|² · m ≤ W²` (from the capacity test `W ≥ 2·4^L·m`);
* `FV_le_nat`: `FV ≤ W · P^(2d) · 3^L` and `three_pow_L_le : 3^L ≤ 2^β`. -/

namespace Cube.CountingLabels
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale (Shape)
open Multiscale.Shape (BState flags flag)
open Multiscale.CountingLabels (cnt)
open Cube.WidthPlan
open Cube.Policy (beta L d)

/-! ## Charged groups -/

/-- `|chargedGroups|² · m ≤ W²`. -/
theorem NG_sq_m_le (k : ℕ) : (shape k).chargedGroups.length ^ 2 * m k ≤ W k ^ 2 := by
  have h1 := Multiscale.CountingLabels.chargedGroups_length_sharp (shape k)
  have h2 := labelBits_ge k
  have hm : m k ≤ 2 ^ (Policy.z k + 1) := by
    unfold m Policy.m; rw [pow_succ]; have := Nat.one_le_two_pow (n := Policy.z k); omega
  have h1 : (shape k).chargedGroups.length ≤ 2 ^ L k * 2 ^ ((shape k).labelBits / 2) := h1
  have hlb : labelBits k = (shape k).labelBits := rfl
  have hhalf : 2 * ((shape k).labelBits / 2) ≤ (shape k).labelBits := Nat.mul_div_le _ _
  unfold W
  calc (shape k).chargedGroups.length ^ 2 * m k
      ≤ (2 ^ L k * 2 ^ ((shape k).labelBits / 2)) ^ 2 * 2 ^ (Policy.z k + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) hm
    _ = 2 ^ (2 * L k + Policy.z k + 1 + 2 * ((shape k).labelBits / 2)) := by
        rw [← pow_add, sq, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (labelBits k + labelBits k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2 ^ labelBits k) ^ 2 := by rw [sq, ← pow_add]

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
  have h := Multiscale.CountingLabels.sum_cnt (shape k) (banks k) (banks_nonzero k) j
    (fun s => s + Shape.target n s) (Shape.srcOK (shape k) (banks k)) (fun c v => rfl)
  have hst := Multiscale.Cover.source_states n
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
  have h := Multiscale.CountingLabels.sum_cnt (shape k) (banks k) (banks_nonzero k) j
    (fun s => Shape.target n s) (Shape.dstOK (shape k) (banks k)) (fun c v => rfl)
  have hst := Multiscale.Cover.dest_states n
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
  have hind := Multiscale.CountingLabels.prod_indep (shape k) (cnt (shape k) (banks k) ok)
    (fun j v w h => Multiscale.CountingLabels.cnt_local (shape k) (banks k) u ok hok j v w h) (i + 1)
  rw [← Multiscale.CountingLabels.level_length_eq] at hind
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
    ∑ j ∈ range (i + 1), (shape k).size j = Multiscale.Policy.prefixSize (L k) (d k) i := by
  unfold Multiscale.Policy.prefixSize
  apply sum_congr rfl
  intro j hj
  exact size_eq k j (by have := mem_range.mp hj; omega)

/-- The policy inequality `2^{r_i} 17^{2 S_i} ≤ 4^β 8^{2 S_i}`. -/
theorem bitsAt_spec (k i : ℕ) (hi : i < d k) :
    2 ^ Multiscale.Policy.blockBits (beta k) i * 17 ^ (2 * Multiscale.Policy.prefixSize (L k) (d k) i) ≤
      2 ^ (2 * beta k) * 8 ^ (2 * Multiscale.Policy.prefixSize (L k) (d k) i) := by
  have hr := (Policy.beta_feasible k).2.1 i hi
  set S := Multiscale.Policy.prefixSize (L k) (d k) i
  set x := 2 ^ (2 * beta k) * 8 ^ (2 * S) / 17 ^ (2 * S)
  have hbb : Multiscale.Policy.blockBits (beta k) i = Nat.log 2 x := rfl
  have hx : x ≠ 0 := by
    intro h0; rw [hbb, h0, Nat.log_zero_right] at hr; omega
  have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx
  have h2 : x * 17 ^ (2 * S) ≤ 2 ^ (2 * beta k) * 8 ^ (2 * S) := Nat.div_mul_le_self _ _
  rw [hbb]
  exact (Nat.mul_le_mul_right _ h1).trans h2

theorem Ab_succ_le (k i : ℕ) :
    2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1 ≤
      (2 * (shape k).size i + 1) * 2 ^ Multiscale.Policy.blockBits (beta k) i := by
  rw [sum_congr rfl (fun p hp => by rw [r_of_block k i p hp]), sum_const, smul_eq_mul]
  change 2 * ((shape k).size i * _) + 1 ≤ _
  have : 1 ≤ 2 ^ Multiscale.Policy.blockBits (beta k) i := Nat.one_le_two_pow
  rw [Nat.mul_sub, mul_one,
    show (2 * (shape k).size i + 1) * 2 ^ Multiscale.Policy.blockBits (beta k) i =
      2 * ((shape k).size i * 2 ^ Multiscale.Policy.blockBits (beta k) i) +
        2 ^ Multiscale.Policy.blockBits (beta k) i by ring]
  omega

/-- `P = L + 2β + 4` (`Cube.Policy.poly`). -/
abbrev Pn (k : ℕ) : ℕ := Policy.poly k

theorem Pn_eq (k : ℕ) : Pn k = L k + 2 * beta k + 4 := rfl

theorem Pn_ge (k : ℕ) : 4 ≤ Pn k := by rw [Pn_eq]; omega

theorem size_le_L (k j : ℕ) : (shape k).size j ≤ L k := by
  unfold Shape.size
  exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]; rfl)

theorem six_Bk_le (k j : ℕ) : 6 * Bk k j ≤ Pn k ^ 7 := by
  have hA : ∑ p ∈ (shape k).block j, (shape k).r p ≤ L k * (2 * beta k) :=
    (sum_le_sum_of_subset (subset_univ _)).trans (labelBits_le k)
  have hn := size_le_L k j
  unfold Bk
  rw [Pn_eq]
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

/-- The squared level bound in natural numbers (weight form). -/
theorem level_sq_le (k i : ℕ) (hi : i < d k) (N : ℕ)
    (hN : N * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j)) :
    N ^ 2 * (2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1) ≤
      (W k * Pn k ^ (7 * (i + 1) + 1) * 2 ^ beta k) ^ 2 := by
  rw [prefix_eq k i hi] at hN
  set S := Multiscale.Policy.prefixSize (L k) (d k) i
  set M := ∏ j ∈ range (i + 1), 6 * Bk k j
  have hWl : Fintype.card (shape k).Label = W k := Multiscale.CountingLabels.card_label _
  rw [hWl] at hN
  have hM : M ≤ Pn k ^ (7 * (i + 1)) := by
    calc M ≤ ∏ _j ∈ range (i + 1), Pn k ^ 7 := prod_le_prod' fun j _ => six_Bk_le k j
      _ = _ := by rw [prod_const, card_range, ← pow_mul]
  have hA := Ab_succ_le k i
  have hb := bitsAt_spec k i hi
  have hn : 2 * (shape k).size i + 1 ≤ Pn k ^ 2 := by
    have := size_le_L k i; rw [Pn_eq, pow_two]; nlinarith
  set Ab1 := 2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1
  set r := Multiscale.Policy.blockBits (beta k) i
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

/-- The source and destination level counts. -/
theorem level_src_mul (k i : ℕ) :
    ((shape k).level (banks k) (Shape.srcOK (shape k) (banks k)) (i + 1)).length *
        8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j) :=
  level_mul_le k i (fun j s => s + Shape.target ((shape k).size j) s)
    (Shape.srcOK (shape k) (banks k)) (fun j c v => rfl) (block_sum_src k)

theorem level_dst_mul (k i : ℕ) :
    ((shape k).level (banks k) (Shape.dstOK (shape k) (banks k)) (i + 1)).length *
        8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j) :=
  level_mul_le k i (fun j s => Shape.target ((shape k).size j) s)
    (Shape.dstOK (shape k) (banks k)) (fun j c v => rfl) (block_sum_dst k)

theorem sum_size_le (k i : ℕ) : ∑ j ∈ range (i + 1), (shape k).size j ≤ L k := by
  rcases Nat.lt_or_ge i (d k) with hi | hi
  · rw [prefix_eq k i hi]
    unfold Multiscale.Policy.prefixSize
    calc ∑ j ∈ range (i + 1), Multiscale.Policy.blockSize (L k) (d k) j
        ≤ ∑ j ∈ range (d k), Multiscale.Policy.blockSize (L k) (d k) j :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      _ = L k := Multiscale.WidthPlan.sum_blockSize _ _ (d_pos k)
  · have hsub : ∑ j ∈ range (i + 1), (shape k).size j = ∑ j ∈ range (d k), (shape k).size j := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
      intro j hj hj'
      simp only [mem_range, not_lt] at hj hj'
      unfold Shape.size Shape.block
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := (shape k).blk_lt p
      change (shape k).blk p = j at hp
      have : (shape k).d = d k := rfl
      omega
    rw [hsub]
    have : ∑ j ∈ range (d k), (shape k).size j = (shape k).L :=
      Multiscale.InputsWidth.sum_size (shape k)
    rw [this]; rfl

/-- Crude level bound (work form): `|level ok (i+1)| ≤ W · P^(7(i+1)) · 17^L`. -/
theorem level_succ_le (k i : ℕ) (ok : ℕ → BState → (shape k).Label → Bool)
    (hN : ((shape k).level (banks k) ok (i + 1)).length * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j)) :
    ((shape k).level (banks k) ok (i + 1)).length ≤ W k * Pn k ^ (7 * (i + 1)) * 17 ^ L k := by
  have hWl : Fintype.card (shape k).Label = W k := Multiscale.CountingLabels.card_label _
  rw [hWl] at hN
  have hM : ∏ j ∈ range (i + 1), 6 * Bk k j ≤ Pn k ^ (7 * (i + 1)) := by
    calc ∏ j ∈ range (i + 1), 6 * Bk k j ≤ ∏ _j ∈ range (i + 1), Pn k ^ 7 :=
          prod_le_prod' fun j _ => six_Bk_le k j
      _ = _ := by rw [prod_const, card_range, ← pow_mul]
  have h8 : 1 ≤ 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) := Nat.one_le_pow _ _ (by norm_num)
  have h17 : 17 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤ 17 ^ L k :=
    Nat.pow_le_pow_right (by norm_num) (sum_size_le k i)
  calc ((shape k).level (banks k) ok (i + 1)).length
      ≤ ((shape k).level (banks k) ok (i + 1)).length * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) :=
        Nat.le_mul_of_pos_right _ h8
    _ ≤ _ := hN
    _ ≤ W k * Pn k ^ (7 * (i + 1)) * 17 ^ L k := by gcongr

theorem level_zero (k : ℕ) (ok : ℕ → BState → (shape k).Label → Bool) :
    ((shape k).level (banks k) ok 0).length = W k := by
  simp only [Shape.level, List.length_map]
  exact (shape k).labels_length

/-- Every source/destination level up to `d` has at most `W · P^(7d) · 17^L` nodes. -/
theorem level_le (k j : ℕ) (hj : j ≤ d k) (src : Bool) :
    ((shape k).level (banks k) (if src then Shape.srcOK (shape k) (banks k) else
      Shape.dstOK (shape k) (banks k)) j).length ≤ W k * Pn k ^ (7 * d k) * 17 ^ L k := by
  have hP : 1 ≤ Pn k := by have := Pn_ge k; omega
  rcases j with _ | i
  · rw [level_zero]
    have : 1 ≤ Pn k ^ (7 * d k) * 17 ^ L k :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  · have h : ((shape k).level (banks k) (if src then Shape.srcOK (shape k) (banks k) else
        Shape.dstOK (shape k) (banks k)) (i + 1)).length ≤ W k * Pn k ^ (7 * (i + 1)) * 17 ^ L k := by
      cases src
      · exact level_succ_le k i _ (level_dst_mul k i)
      · exact level_succ_le k i _ (level_src_mul k i)
    refine h.trans ?_
    have : Pn k ^ (7 * (i + 1)) ≤ Pn k ^ (7 * d k) := Nat.pow_le_pow_right hP (by omega)
    gcongr

/-! ## The free volume -/

theorem block_inter_sum (k : ℕ) (D : Finset (Fin (shape k).L)) :
    ∑ i : Fin (shape k).d, (D ∩ (shape k).block i).card = D.card := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (D ∩ (shape k).block i).card),
    card_eq_sum_card_fiberwise (f := (shape k).blk) (t := range (shape k).d)
      (fun p _ => mem_range.mpr ((shape k).blk_lt p))]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext p
  simp [Shape.block]

theorem forms_le (k i s : ℕ) :
    ((banks k).forms i s).length ≤ 2 ^ s * Pn k ^ 2 := by
  have h1 := (shape k).greedyBanks_forms_length i s
  have hA : ∑ p ∈ (shape k).block i, (shape k).r p ≤ L k * (2 * beta k) :=
    (sum_le_sum_of_subset (subset_univ _)).trans (labelBits_le k)
  have hP : ∑ p ∈ (shape k).block i, (shape k).r p + 2 ≤ Pn k ^ 2 := by
    rw [Pn_eq]
    have : L k * (2 * beta k) + 2 ≤ (L k + 2 * beta k + 4) ^ 2 := by nlinarith
    omega
  have hs : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  calc ((banks k).forms i s).length ≤ 2 ^ s * (∑ p ∈ (shape k).block i, (shape k).r p + 1) + 1 := h1
    _ ≤ 2 ^ s * (∑ p ∈ (shape k).block i, (shape k).r p + 2) := by nlinarith
    _ ≤ 2 ^ s * Pn k ^ 2 := Nat.mul_le_mul_left _ hP

theorem three_pow_L_le (k : ℕ) : 3 ^ L k ≤ 2 ^ beta k := by
  have h1 : L k ≤ Nat.log 3 (2 ^ beta k) := by
    show Multiscale.Policy.oddL (beta k) ≤ _
    unfold Multiscale.Policy.oddL; dsimp only; split_ifs <;> omega
  exact (Nat.pow_le_pow_right (by norm_num) h1).trans
    (Nat.pow_log_le_self 3 (by positivity))

/-- The free volume of the cube plan: `Σ_σ 2^(ell σ) ≤ W · P^(2d) · 3^L`. -/
noncomputable def FV (k : ℕ) : ℕ := Multiscale.InputsWeight.freeVol (banks k)

theorem FV_le_nat (k : ℕ) : FV k ≤ W k * Pn k ^ (2 * d k) * 3 ^ L k := by
  have h := Multiscale.FreeVolume.freeVol_le (banks k)
  have hD : ∀ D : Finset (Fin (shape k).L),
      ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length ≤
        2 ^ D.card * Pn k ^ (2 * d k) := by
    intro D
    calc ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length
        ≤ ∏ i : Fin (shape k).d, (2 ^ (D ∩ (shape k).block i).card * Pn k ^ 2) :=
          prod_le_prod' fun i _ => forms_le k i _
      _ = 2 ^ D.card * Pn k ^ (2 * d k) := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, block_inter_sum, prod_const, card_univ,
            Fintype.card_fin, ← pow_mul]
          congr 2
  have hsum : ∑ D : Finset (Fin (shape k).L), 2 ^ D.card = 3 ^ L k := by
    have := Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (univ : Finset (Fin (shape k).L))
    simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at this
    rw [this]; rfl
  unfold FV
  calc Multiscale.InputsWeight.freeVol (banks k)
      ≤ 2 ^ (shape k).labelBits * ∑ D : Finset (Fin (shape k).L),
          ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length := h
    _ ≤ 2 ^ (shape k).labelBits * ∑ D : Finset (Fin (shape k).L), 2 ^ D.card * Pn k ^ (2 * d k) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun D _ => hD D)
    _ = W k * Pn k ^ (2 * d k) * 3 ^ L k := by
        rw [← sum_mul, hsum]; unfold W labelBits; ring

theorem shape_d_le (k : ℕ) : (shape k).d ≤ (shape k).L := by
  show max 1 (Nat.sqrt (L k)) ≤ L k
  exact max_le (L_pos k) (Nat.sqrt_le_self _)

end Cube.CountingLabels


