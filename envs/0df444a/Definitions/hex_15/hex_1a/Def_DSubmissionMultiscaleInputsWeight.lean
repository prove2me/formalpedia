-- Prove2me | Definitions.hex_15.hex_1a.Def_DSubmissionMultiscaleInputsWeight
-- name    : DSubmissionMultiscaleInputsWeight
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:21:07.561658+00:00
-- url     : https://prove2.me/theorems/151aacdf-c0d2-597e-b5a1-f176e20f55bb
-- title:
--   D module Submission.Multiscale.InputsWeight
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_f5.hex_14.Def_DSubmissionMultiscaleCountingGrades
import Definitions.hex_2b.hex_dc.Def_DSubmissionMultiscaleCountingLabels
import Definitions.hex_6a.hex_f9.Def_DSubmissionAdaptiveNativePackedWalshGauge
import Definitions.hex_ba.hex_59.Def_DSubmissionAdaptiveNativeLinearChargedCoefficientsRAM
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_89.hex_54.Def_DSubmissionMultiscaleTopLevel
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_7d.hex_86.Def_DSubmissionAdaptiveEnvelopeLocalKernel
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The callback weight of the multiscale step (`Inputs.weight_le`)

Notation: `H = m + a`, `V = 2^(f·2H)`, `R_g = C(2t,g)`, `W = 2^labelBits`, and
`gam k V = V / (2^k √(k+1))`.

* Every callback list is a flatMap of `replicate c u` blocks whose volume is
  `c · 2^u ≤ n · V`. So a block weighs at most `n · gam k V · √(u+1)` (`block_le`).
* One boundary weighs at most `gam·(R_src·TI + R_dst·TO + (R_src+R_dst)·FV·√(2fL+1)
  + R_dst·m·NG·√(2f(a+1)+1)) + (2+2NK)·V/2^k` (`bdry_le`).
* One traversal visits grades with total rows `≤ 2·4^t` per side (`CountingGrades`), and
  the packing gives `groups·chunks·V ≤ 2·2^k/(W R)`.
* `4^t ≤ 2√t·R` and `(fA+1)/(k+1) ≤ (A+1)/(2H)` cancel the grade inflation.

See `notes/multiscale-weight-counting.md` for the full chain. The free rectangles use coset
coordinates (`ell σ = Σ_{p∈D} (r_p - 1)`, red sources and blue destinations only), so
`FV = Σ_σ 2^(ell σ) ≤ W·Pn^(2d)·3^L`; that bound and `Inputs.weight_le` are in
`FreeVolume.lean`. (With all `2^(Σ r_p)` labels per side, `FV ≥ W·4^L/2` and the bound fails.) -/

namespace Multiscale.InputsWeight
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Filter
open AdaptiveDFT
open AdaptiveDFT.AdaptiveRootFreeDriver (scale)
open AdaptiveDFT.FlatMiddleSchedulerRAM (chunks capacity)
open Multiscale.WidthPlan Multiscale.TopLevel
open Policy (beta L d)
noncomputable section

/-! ## Weighted sums of width lists -/

/-- The normalized weight of a list of widths at parent width `k`. -/
def wsum (k : ℕ) (l : List ℕ) : ℝ := (l.map fun u => scale u / scale k).sum

theorem wsum_append (k : ℕ) (x y : List ℕ) : wsum k (x ++ y) = wsum k x + wsum k y := by
  simp [wsum, List.map_append, List.sum_append]

theorem wsum_flatMap {α : Type*} (k : ℕ) (l : List α) (g : α → List ℕ) :
    wsum k (l.flatMap g) = (l.map fun a => wsum k (g a)).sum := by
  induction l with
  | nil => simp [wsum]
  | cons a l ih => rw [List.flatMap_cons, wsum_append, ih, List.map_cons, List.sum_cons]

theorem wsum_flatMap_range (k n : ℕ) (g : ℕ → List ℕ) :
    wsum k ((List.range n).flatMap g) = ∑ i ∈ range n, wsum k (g i) := by
  induction n with
  | zero => simp [wsum]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, wsum_append, ih, sum_range_succ]
    simp [wsum]

theorem wsum_replicate (k c u : ℕ) : wsum k (List.replicate c u) = c * (scale u / scale k) := by
  simp [wsum, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

theorem wsum_flatten_replicate (k n : ℕ) (l : List ℕ) :
    wsum k (List.replicate n l).flatten = n * wsum k l := by
  induction n with
  | zero => simp [wsum]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, wsum_append, ih]; push_cast; ring

theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale; positivity

theorem wsum_nonneg (k : ℕ) (l : List ℕ) : 0 ≤ wsum k l := by
  unfold wsum
  apply List.sum_nonneg
  intro x hx
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
  exact div_nonneg (scale_pos u).le (scale_pos k).le

/-- `gam k V = V / (2^k √(k+1))`. -/
def gam (k V : ℕ) : ℝ := (V : ℝ) / ((2 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1))

theorem gam_nonneg (k V : ℕ) : 0 ≤ gam k V := by unfold gam; positivity

theorem den_pos (k : ℕ) : 0 < (2 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1) := by positivity

/-- A block of `c` calls of width `u` with volume `c·2^u ≤ n·V`. -/
theorem block_le (k c u n V : ℕ) (h : c * 2 ^ u ≤ n * V) :
    wsum k (List.replicate c u) ≤ n * gam k V * Real.sqrt ((u : ℝ) + 1) := by
  rw [wsum_replicate]
  have hc : (c : ℝ) * 2 ^ u ≤ n * V := by exact_mod_cast h
  have hD := den_pos k
  unfold scale gam
  push_cast
  rw [show (c : ℝ) * ((2 : ℝ) ^ u * Real.sqrt ((u : ℝ) + 1) / ((2 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1)))
      = (c * 2 ^ u) * Real.sqrt ((u : ℝ) + 1) / ((2 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1)) by ring,
    show (n : ℝ) * ((V : ℝ) / ((2 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1))) * Real.sqrt ((u : ℝ) + 1)
      = (n * V) * Real.sqrt ((u : ℝ) + 1) / ((2 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1)) by ring]
  gcongr

/-- A call of width `u ≤ low ≤ k` weighs at most `2^low / 2^k`. -/
theorem single_le (k u low : ℕ) (hu : u ≤ low) (hl : low ≤ k) :
    scale u / scale k ≤ (2 : ℝ) ^ low / 2 ^ k := by
  have hD := den_pos k
  unfold scale
  push_cast
  rw [div_le_div_iff₀ hD (by positivity)]
  have h1 : (2 : ℝ) ^ u ≤ 2 ^ low := pow_le_pow_right₀ (by norm_num) hu
  have h2 : Real.sqrt ((u : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by have : (u : ℝ) ≤ k := by exact_mod_cast hu.trans hl
                          linarith)
  have h3 : 0 ≤ Real.sqrt ((u : ℝ) + 1) := Real.sqrt_nonneg _
  calc (2 : ℝ) ^ u * Real.sqrt ((u : ℝ) + 1) * 2 ^ k ≤ 2 ^ low * Real.sqrt ((k : ℝ) + 1) * 2 ^ k := by
        gcongr
    _ = 2 ^ low * (2 ^ k * Real.sqrt ((k : ℝ) + 1)) := by ring

theorem wsum_le_length (k low : ℕ) (l : List ℕ) (hl : ∀ u ∈ l, u ≤ low) (hk : low ≤ k) :
    wsum k l ≤ l.length * ((2 : ℝ) ^ low / 2 ^ k) := by
  induction l with
  | nil => simp [wsum]
  | cons u l ih =>
    have h1 := single_le k u low (hl u (by simp)) hk
    have h2 := ih (fun x hx => hl x (by simp [hx]))
    simp only [wsum, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    push_cast
    linarith

theorem sqrt_mono_nat {a b : ℕ} (h : a ≤ b) : Real.sqrt ((a : ℝ) + 1) ≤ Real.sqrt ((b : ℝ) + 1) :=
  Real.sqrt_le_sqrt (by have : (a : ℝ) ≤ b := by exact_mod_cast h
                        linarith)

/-! ## Tree levels -/

theorem axes_le_len (flags : Tape ℕ) : (LinearBundleRAM.axes flags).card ≤ flags.len := by
  unfold LinearBundleRAM.axes
  exact (card_filter_le _ _).trans (card_range _).le

theorem childCount_vol (flags : Tape ℕ) (f : ℕ) :
    LinearBundleRAM.childCount flags f * 2 ^ (f * (LinearBundleRAM.axes flags).card) ≤
      2 ^ (f * flags.len) := by
  unfold LinearBundleRAM.childCount
  split_ifs
  · simp
  · rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (axes_le_len flags)]

theorem tree_wsum_le (k f R H A : ℕ) (D : Tape TreeBundleRAM.Descriptor.T)
    (hlen : ∀ e < D.len, (TreeBundleRAM.flagsAt D e).len = 2 * H)
    (hA : ∀ e < D.len, (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card ≤ A) :
    wsum k (Shape.treeCallbacks f R D) ≤
      D.len * R * gam k (2 ^ (f * (2 * H))) * Real.sqrt ((f * A : ℕ) + 1) := by
  unfold Shape.treeCallbacks
  rw [wsum_flatMap_range]
  have hterm : ∀ e ∈ range D.len, wsum k (List.replicate
      (R * LinearBundleRAM.childCount (TreeBundleRAM.flagsAt D e) f)
      (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card)) ≤
      R * gam k (2 ^ (f * (2 * H))) * Real.sqrt ((f * A : ℕ) + 1) := by
    intro e he
    have he' := mem_range.mp he
    have hv := childCount_vol (TreeBundleRAM.flagsAt D e) f
    rw [hlen e he'] at hv
    refine (block_le k _ _ R (2 ^ (f * (2 * H))) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hv)).trans ?_
    have := sqrt_mono_nat (Nat.mul_le_mul_left f (hA e he'))
    have := gam_nonneg k (2 ^ (f * (2 * H)))
    gcongr
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## List sums -/

theorem list_sum_le {α : Type*} (l : List α) (F : α → ℝ) (g : α → ℕ) (c : ℝ)
    (h : ∀ x ∈ l, F x ≤ g x * c) : (l.map F).sum ≤ ((l.map g).sum : ℕ) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.cast_add]
    linarith

theorem list_sum_le_const {α : Type*} (l : List α) (F : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, F x ≤ c) : (l.map F).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith

/-! ## One boundary -/

section Boundary
variable {S : Shape} (B : S.Banks) (m f t : ℕ)

/-- The free volume: local labels of all realized keys (one endpoint side). -/
def freeVol : ℕ := ((S.keyList B).map fun σ => 2 ^ S.ell σ).sum

theorem ingress_le (k src : ℕ) (Ai : ℕ → ℕ)
    (hAi : ∀ i < S.d, ∀ e < (S.ingressLevel B m i).len,
      (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.ingressLevel B m i) e)).card ≤ Ai i) :
    wsum k (Shape.ingressCallbacks B m f t src) ≤
      ∑ i ∈ range S.d, ((S.level B (Shape.srcOK S B) (i + 1)).length * ((2 * t).choose src) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * Ai i : ℕ) + 1)) := by
  unfold Shape.ingressCallbacks
  rw [wsum_flatMap_range]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hD : (S.ingressLevel B m i).len = (S.level B (Shape.srcOK S B) (i + 1)).length := by
    simp only [Shape.ingressLevel, Tape.len_tab]
  have := tree_wsum_le k f ((2 * t).choose src) (m + S.auxDim) (Ai i) (S.ingressLevel B m i)
    (fun e he => ?_) (hAi i hi')
  · rwa [hD] at this
  have he' : e < (S.level B (Shape.srcOK S B) (i + 1)).length := hD ▸ he
  rw [(S.ingressLevel_look B m i e he').2]
  simp only [Shape.flags, Tape.len_tab, Shape.H]

theorem egress_le (k dst : ℕ) (Ao : ℕ → ℕ)
    (hAo : ∀ i < S.d, ∀ e < (S.egressLevel B m i).len,
      (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.egressLevel B m i) e)).card ≤ Ao i) :
    wsum k (Shape.egressCallbacks B m f t dst) ≤
      ∑ i ∈ range S.d, ((S.level B (Shape.dstOK S B) (i + 1)).length * ((2 * t).choose dst) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * Ao i : ℕ) + 1)) := by
  unfold Shape.egressCallbacks
  rw [wsum_flatMap_range]
  refine le_trans ?_ (le_of_eq (Finset.sum_range_reflect (fun i =>
    ((S.level B (Shape.dstOK S B) (i + 1)).length * ((2 * t).choose dst) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * Ao i : ℕ) + 1) : ℝ)) S.d))
  apply sum_le_sum
  intro i hi
  have hi' : S.d - 1 - i < S.d := by have := mem_range.mp hi; omega
  have hD : (S.egressLevel B m (S.d - 1 - i)).len =
      (S.level B (Shape.dstOK S B) (S.d - 1 - i + 1)).length := by
    simp only [Shape.egressLevel, Tape.len_tab]
  have := tree_wsum_le k f ((2 * t).choose dst) (m + S.auxDim) (Ao (S.d - 1 - i))
    (S.egressLevel B m (S.d - 1 - i)) (fun e he => ?_) (hAo _ hi')
  · rwa [hD] at this
  have he' : e < (S.level B (Shape.dstOK S B) (S.d - 1 - i + 1)).length := hD ▸ he
  rw [(S.egressLevel_look B m _ e he').2]
  simp only [Shape.flags, Tape.len_tab, Shape.H]

theorem hsOf_le_L (σ : S.Key) : S.hsOf σ ≤ S.L := by
  have := S.p₀.isLt
  unfold Shape.hsOf; split_ifs <;> omega

theorem hdOf_le_L (σ : S.Key) : S.hdOf σ ≤ S.L := by
  unfold Shape.hdOf; split_ifs <;> omega

theorem endpoint_le (k E Rw h : ℕ) (hm : 0 < m) (hh : h ≤ S.auxDim) (hhL : h ≤ S.L) :
    wsum k (List.replicate (E * Rw * AdaptiveDFT.FreeRectangleEndpointsRAM.count (m + S.auxDim) m h f)
      (f * (2 * h))) ≤
      (E * Rw : ℕ) * gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * S.L) : ℕ) + 1) := by
  have hv := AdaptiveDFT.FreeRectangleEndpointsRAM.recursive_volume (m + S.auxDim) m h f E Rw
    (by omega) (by omega)
  refine (block_le k _ _ (E * Rw) (2 ^ (f * (2 * (m + S.auxDim)))) ?_).trans ?_
  · rw [hv]; split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  · have := sqrt_mono_nat (Nat.mul_le_mul_left f (show 2 * h ≤ 2 * S.L by omega))
    have := gam_nonneg k (2 ^ (f * (2 * (m + S.auxDim))))
    gcongr

theorem free_le (k src dst : ℕ) (hm : 0 < m) :
    wsum k (Shape.freeCallbacks B m f t src dst) ≤
      (freeVol B : ℕ) * (((2 * t).choose src + (2 * t).choose dst : ℕ) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * S.L) : ℕ) + 1)) := by
  unfold Shape.freeCallbacks freeVol
  rw [wsum_flatMap]
  apply list_sum_le
  intro σ hσ
  rw [wsum_append]
  have h1 := endpoint_le m f k (2 ^ S.ell σ) ((2 * t).choose src) (S.hsOf σ) hm (S.hsOf_le B hσ)
    (hsOf_le_L σ)
  have h2 := endpoint_le m f k (2 ^ S.ell σ) ((2 * t).choose dst) (S.hdOf σ) hm (S.hdOf_le σ)
    (hdOf_le_L σ)
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by push_cast; ring

theorem matched_le (t j src dst : ℕ) :
    (AdaptiveDFT.ChargedRectangleQueriesRAM.matched (Shape.rankTape t j src dst)).card ≤
      (2 * t).choose dst := by
  unfold AdaptiveDFT.ChargedRectangleQueriesRAM.matched
  refine (card_filter_le _ _).trans ?_
  rw [card_range]
  unfold Shape.rankTape AdaptiveDFT.QueryGradeDirectoryRAM.ranks
  rw [Tape.len_tab, AdaptiveDFT.SparseMiddleGradesRAM.grade_len]

theorem charged_le (k src dst : ℕ) (hm : 0 < m) :
    wsum k (Shape.chargedCallbacks (S := S) m f t src dst) ≤
      (S.chargedGroups).length * (m * (((2 * t).choose dst : ℕ) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * (S.auxDim + 1)) : ℕ) + 1))) := by
  unfold Shape.chargedCallbacks
  rw [wsum_flatMap]
  apply list_sum_le_const
  intro g _
  rw [wsum_flatMap_range]
  refine (sum_le_sum fun j _ => block_le k _ _ ((2 * t).choose dst)
    (2 ^ (f * (2 * (m + S.auxDim)))) ?_).trans (le_of_eq ?_)
  · rw [Nat.mul_assoc, ← pow_add, ← Nat.mul_add,
      show 2 * (m - 1) + 2 * (S.auxDim + 1) = 2 * (m + S.auxDim) by omega]
    exact Nat.mul_le_mul_right _ (matched_le t j src dst)
  · rw [sum_const, card_range, nsmul_eq_mul]

theorem sentinel_le (k src dst : ℕ) (hm : 0 < m) (hk : f * (2 * (m + S.auxDim)) ≤ k) :
    wsum k (Shape.sentinelCallbacks B f) ≤
      (2 + 2 * (S.keyList B).length : ℕ) * ((2 : ℝ) ^ (f * (2 * (m + S.auxDim))) / 2 ^ k) := by
  have hmem : ∀ u ∈ Shape.sentinelCallbacks B f, u ≤ f * (2 * (m + S.auxDim)) := by
    intro u hu
    have h1 := InputsWidth.boundaryCallbacks_le S B m f 0 src dst u (by
      unfold Shape.boundaryCallbacks; exact List.mem_append_right _ hu)
    exact h1.trans (Nat.mul_le_mul_left f (by omega))
  refine (wsum_le_length k _ _ hmem hk).trans ?_
  have hlen : (Shape.sentinelCallbacks B f).length ≤ 2 + 2 * (S.keyList B).length := by
    unfold Shape.sentinelCallbacks
    simp only [List.length_cons]
    have := InputsWidth.flatMap_length_le (S.keyList B)
      (fun σ => [f * (2 * S.hsOf σ), f * (2 * S.hdOf σ)]) 2 (fun _ _ => by simp)
    omega
  have : ((Shape.sentinelCallbacks B f).length : ℝ) ≤ (2 + 2 * (S.keyList B).length : ℕ) := by
    exact_mod_cast hlen
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (f * (2 * (m + S.auxDim))) / 2 ^ k := by positivity
  gcongr

/-- One boundary: trees, free endpoints, charged bundles and sentinels. -/
theorem bdry_le (k src dst : ℕ) (hm : 0 < m) (hk : f * (2 * (m + S.auxDim)) ≤ k)
    (Ai Ao : ℕ → ℕ)
    (hAi : ∀ i < S.d, ∀ e < (S.ingressLevel B m i).len,
      (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.ingressLevel B m i) e)).card ≤ Ai i)
    (hAo : ∀ i < S.d, ∀ e < (S.egressLevel B m i).len,
      (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.egressLevel B m i) e)).card ≤ Ao i) :
    wsum k (S.boundaryCallbacks B m f t src dst) ≤
      ∑ i ∈ range S.d, ((S.level B (Shape.srcOK S B) (i + 1)).length * ((2 * t).choose src) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * Ai i : ℕ) + 1)) +
      (freeVol B : ℕ) * (((2 * t).choose src + (2 * t).choose dst : ℕ) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * S.L) : ℕ) + 1)) +
      ∑ i ∈ range S.d, ((S.level B (Shape.dstOK S B) (i + 1)).length * ((2 * t).choose dst) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * Ao i : ℕ) + 1)) +
      (S.chargedGroups).length * (m * (((2 * t).choose dst : ℕ) *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * (S.auxDim + 1)) : ℕ) + 1))) +
      (2 + 2 * (S.keyList B).length : ℕ) * ((2 : ℝ) ^ (f * (2 * (m + S.auxDim))) / 2 ^ k) := by
  unfold Shape.boundaryCallbacks
  rw [wsum_append, wsum_append, wsum_append, wsum_append]
  have h1 := ingress_le B m f t k src Ai hAi
  have h2 := free_le B m f t k src dst hm
  have h3 := egress_le B m f t k dst Ao hAo
  have h4 := charged_le (S := S) m f t k src dst hm
  have h5 := sentinel_le B m f k src dst hm hk
  linarith

end Boundary

/-! ## The concrete plan at width `k` -/

section Concrete

/-- The packed row volume `V = 2^low`. -/
def V (k : ℕ) : ℕ := 2 ^ (f k * (2 * (m k + a k)))

theorem V_eq (k : ℕ) : V k = 2 ^ low k := by
  unfold V low; congr 1; ring

/-- Ingress and egress level sizes. -/
def lvlS (k i : ℕ) : ℕ := ((shape k).level (banks k) (Shape.srcOK (shape k) (banks k)) (i + 1)).length
def lvlD (k i : ℕ) : ℕ := ((shape k).level (banks k) (Shape.dstOK (shape k) (banks k)) (i + 1)).length

/-- Axis bound of a block-`i` tree node: out-slots of block `i` in both halves. -/
def Ab (k i : ℕ) : ℕ := 2 * ∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)

def NK (k : ℕ) : ℕ := ((shape k).keyList (banks k)).length
def NG (k : ℕ) : ℕ := ((shape k).chargedGroups).length
def FV (k : ℕ) : ℕ := freeVol (banks k)

/-- Tree, free and charged sums, before normalization. -/
def TI (k : ℕ) : ℝ := ∑ i ∈ range (d k), (lvlS k i : ℝ) * Real.sqrt ((f k * Ab k i : ℕ) + 1)
def TO (k : ℕ) : ℝ := ∑ i ∈ range (d k), (lvlD k i : ℝ) * Real.sqrt ((f k * Ab k i : ℕ) + 1)
def FS (k : ℕ) : ℝ := (FV k : ℝ) * Real.sqrt ((f k * (2 * (shape k).L) : ℕ) + 1)
def CH (k : ℕ) : ℝ := (NG k : ℝ) * m k * Real.sqrt ((f k * (2 * (a k + 1)) : ℕ) + 1)
def Zs (k : ℕ) : ℝ := (2 + 2 * NK k : ℕ) * ((2 : ℝ) ^ (f k * (2 * (m k + a k))) / 2 ^ k)

theorem TI_nonneg (k : ℕ) : 0 ≤ TI k := sum_nonneg fun _ _ => by positivity
theorem TO_nonneg (k : ℕ) : 0 ≤ TO k := sum_nonneg fun _ _ => by positivity
theorem FS_nonneg (k : ℕ) : 0 ≤ FS k := by unfold FS; positivity
theorem CH_nonneg (k : ℕ) : 0 ≤ CH k := by unfold CH; positivity

/-- The flags of a level-`(i+1)` tree node are nonzero only at the out-slots of block `i`. -/
theorem tree_axes_le (k : ℕ) (want : OAI.PowerSaving.Binary.F) (i : ℕ) (c : Shape.BState)
    (v : (shape k).Label) :
    (LinearBundleRAM.axes (Shape.flags (shape k) (banks k) (m k) want i c v)).card ≤ Ab k i :=
  CountingLabels.tree_axes_le (shape k) (banks k) (m k) want i c v

theorem hAi (k : ℕ) : ∀ i < (shape k).d, ∀ e < ((shape k).ingressLevel (banks k) (m k) i).len,
    (LinearBundleRAM.axes (TreeBundleRAM.flagsAt ((shape k).ingressLevel (banks k) (m k) i) e)).card ≤
      Ab k i := by
  intro i _ e he
  have he' : e < ((shape k).level (banks k) (Shape.srcOK _ (banks k)) (i + 1)).length := by
    simpa only [Shape.ingressLevel, Tape.len_tab] using he
  rw [((shape k).ingressLevel_look (banks k) (m k) i e he').2]
  exact tree_axes_le k _ i _ _

theorem hAo (k : ℕ) : ∀ i < (shape k).d, ∀ e < ((shape k).egressLevel (banks k) (m k) i).len,
    (LinearBundleRAM.axes (TreeBundleRAM.flagsAt ((shape k).egressLevel (banks k) (m k) i) e)).card ≤
      Ab k i := by
  intro i _ e he
  have he' : e < ((shape k).level (banks k) (Shape.dstOK _ (banks k)) (i + 1)).length := by
    simpa only [Shape.egressLevel, Tape.len_tab] using he
  rw [((shape k).egressLevel_look (banks k) (m k) i e he').2]
  exact tree_axes_le k _ i _ _

/-- One concrete boundary in the form `R_src·X + R_dst·Y + Z`. -/
theorem bdry_concrete (k src dst : ℕ) (hk : f k * (2 * (m k + a k)) ≤ k) :
    wsum k ((shape k).boundaryCallbacks (banks k) (m k) (f k) (t k) src dst) ≤
      ((2 * t k).choose src : ℕ) * (gam k (V k) * (TI k + FS k)) +
      ((2 * t k).choose dst : ℕ) * (gam k (V k) * (TO k + FS k + CH k)) + Zs k := by
  have h := bdry_le (banks k) (m k) (f k) (t k) k src dst (m_pos k) hk (Ab k) (Ab k) (hAi k) (hAo k)
  have e1 : ∑ i ∈ range (shape k).d, (((shape k).level (banks k) (Shape.srcOK (shape k) (banks k))
      (i + 1)).length * ((2 * t k).choose src : ℕ) * gam k (2 ^ (f k * (2 * (m k + (shape k).auxDim)))) *
      Real.sqrt ((f k * Ab k i : ℕ) + 1) : ℝ) = ((2 * t k).choose src : ℕ) * (gam k (V k) * TI k) := by
    unfold TI V; rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl; intro i _; unfold lvlS a; ring
  have e2 : ∑ i ∈ range (shape k).d, (((shape k).level (banks k) (Shape.dstOK (shape k) (banks k))
      (i + 1)).length * ((2 * t k).choose dst : ℕ) * gam k (2 ^ (f k * (2 * (m k + (shape k).auxDim)))) *
      Real.sqrt ((f k * Ab k i : ℕ) + 1) : ℝ) = ((2 * t k).choose dst : ℕ) * (gam k (V k) * TO k) := by
    unfold TO V; rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl; intro i _; unfold lvlD a; ring
  rw [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  unfold FS CH Zs FV NG NK V a
  push_cast
  ring

theorem X_nonneg (k : ℕ) : 0 ≤ gam k (V k) * (TI k + FS k) := by
  unfold TI FS; have := gam_nonneg k (V k)
  have : 0 ≤ ∑ i ∈ range (d k), (lvlS k i : ℝ) * Real.sqrt ((f k * Ab k i : ℕ) + 1) :=
    sum_nonneg fun _ _ => by positivity
  positivity

theorem Y_nonneg (k : ℕ) : 0 ≤ gam k (V k) * (TO k + FS k + CH k) := by
  unfold TO FS CH; have := gam_nonneg k (V k)
  have : 0 ≤ ∑ i ∈ range (d k), (lvlD k i : ℝ) * Real.sqrt ((f k * Ab k i : ℕ) + 1) :=
    sum_nonneg fun _ _ => by positivity
  positivity

/-- One bank traversal. -/
theorem trav_le (k : ℕ) (hk : f k * (2 * (m k + a k)) ≤ k) :
    wsum k (travCalls k) ≤
      (2 * 4 ^ t k : ℕ) * (gam k (V k) * (TI k + FS k)) +
      (2 * 4 ^ t k : ℕ) * (gam k (V k) * (TO k + FS k + CH k)) + (2 * t k : ℕ) * Zs k := by
  unfold travCalls
  rw [wsum_flatMap_range]
  set X := gam k (V k) * (TI k + FS k)
  set Y := gam k (V k) * (TO k + FS k + CH k)
  have hX : 0 ≤ X := X_nonneg k
  have hY : 0 ≤ Y := Y_nonneg k
  have hterm : ∀ i ∈ range (t k), wsum k
      ((shape k).boundaryCallbacks (banks k) (m k) (f k) (t k) (t k - i) (t k - i - 1) ++
        (shape k).boundaryCallbacks (banks k) (m k) (f k) (t k) i (i + 1)) ≤
      (((2 * t k).choose (t k - i) + (2 * t k).choose i : ℕ) : ℝ) * X +
      (((2 * t k).choose (t k - i - 1) + (2 * t k).choose (i + 1) : ℕ) : ℝ) * Y + 2 * Zs k := by
    intro i _
    rw [wsum_append]
    have h1 := bdry_concrete k (t k - i) (t k - i - 1) hk
    have h2 := bdry_concrete k i (i + 1) hk
    push_cast
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  have hs : (∑ i ∈ range (t k), (((2 * t k).choose (t k - i) + (2 * t k).choose i : ℕ) : ℝ)) ≤
      (2 * 4 ^ t k : ℕ) := by
    rw [← Nat.cast_sum]; exact_mod_cast CountingGrades.src_rows_le (t k)
  have hd : (∑ i ∈ range (t k), (((2 * t k).choose (t k - i - 1) + (2 * t k).choose (i + 1) : ℕ) : ℝ)) ≤
      (2 * 4 ^ t k : ℕ) := by
    rw [← Nat.cast_sum]; exact_mod_cast CountingGrades.dst_rows_le (t k)
  have := mul_le_mul_of_nonneg_right hs hX
  have h2 := mul_le_mul_of_nonneg_right hd hY
  push_cast at this h2 ⊢
  linarith

/-- The packing: `groups·chunks·V·(W·R) ≤ 2·2^k`. -/
theorem GV_le (k : ℕ) (hf : 0 < f k) :
    groups k * chunks (R k) (slots k) * V k * (W k * R k) ≤ 2 * 2 ^ k := by
  have hfill := fill k hf
  unfold capacity at hfill
  have hRS := R_le_slots k
  have hR := R_pos k
  have hch : chunks (R k) (slots k) * R k ≤ 2 * slots k := by
    unfold chunks
    have := Nat.div_mul_le_self (slots k - 1) (R k)
    rw [Nat.add_mul, one_mul]
    omega
  rw [V_eq, hfill]
  calc groups k * chunks (R k) (slots k) * 2 ^ low k * (W k * R k)
      = groups k * 2 ^ low k * W k * (chunks (R k) (slots k) * R k) := by ring
    _ ≤ groups k * 2 ^ low k * W k * (2 * slots k) := Nat.mul_le_mul_left _ hch
    _ = 2 * (groups k * (W k * slots k * 2 ^ low k)) := by ring

end Concrete

/-! ## Normalization -/

section Normal

theorem t_pos (k : ℕ) : 1 ≤ t k := by have := m_pos k; unfold t; omega

theorem t_le_m (k : ℕ) : t k ≤ m k := by have := m_pos k; unfold t; omega

/-- The weighted sum of all calls is `wsum` of `calls`. -/
theorem weight_eq (k : ℕ) :
    ((calls k).map fun u => scale u / scale k).sum =
      (groups k * chunks (R k) (slots k) : ℕ) * wsum k (travCalls k) := by
  change wsum k (calls k) = _
  unfold calls; rw [wsum_flatten_replicate]

/-- The reduced weight: grades, packing and blocks are counted. -/
theorem weight_reduce (k : ℕ) (hf : 0 < f k) :
    ((calls k).map fun u => scale u / scale k).sum ≤
      4 / (W k : ℝ) * ((4 : ℝ) ^ t k / ((R k : ℝ) * Real.sqrt ((k : ℝ) + 1))) *
          (TI k + TO k + 2 * FS k + CH k) +
        4 * (t k : ℝ) * (2 + 2 * NK k : ℕ) / ((W k : ℝ) * R k) := by
  have hk : f k * (2 * (m k + a k)) ≤ k := by
    have := low_le_k k; unfold low at this; rw [show f k * (2 * (m k + a k)) = 2 * (m k + a k) * f k by ring]
    exact this
  rw [weight_eq]
  set G : ℝ := ((groups k * chunks (R k) (slots k) : ℕ) : ℝ)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have ht := trav_le k hk
  have hGV : G * V k * (W k * R k) ≤ 2 * 2 ^ k := by
    have := GV_le k hf
    have : ((groups k * chunks (R k) (slots k) * V k * (W k * R k) : ℕ) : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) :=
      by exact_mod_cast this
    push_cast at this ⊢; simpa [G] using this
  have hW : 0 < (W k : ℝ) := by exact_mod_cast W_pos k
  have hR : 0 < (R k : ℝ) := by exact_mod_cast R_pos k
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hA : G * gam k (V k) ≤ 2 / ((W k : ℝ) * R k * Real.sqrt ((k : ℝ) + 1)) := by
    unfold gam
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hB : G * ((2 : ℝ) ^ (f k * (2 * (m k + a k))) / 2 ^ k) ≤ 2 / ((W k : ℝ) * R k) := by
    have hV : ((V k : ℕ) : ℝ) = (2 : ℝ) ^ (f k * (2 * (m k + a k))) := by unfold V; push_cast; rfl
    rw [← hV, ← mul_div_assoc, div_le_div_iff₀ h2k (by positivity)]
    nlinarith
  set X := TI k + FS k
  set Y := TO k + FS k + CH k
  have hX := X_nonneg k
  have hY := Y_nonneg k
  have hTOT : 0 ≤ TI k + TO k + 2 * FS k + CH k := by
    have := TI_nonneg k; have := TO_nonneg k; have := FS_nonneg k; have := CH_nonneg k
    linarith
  calc G * wsum k (travCalls k)
      ≤ G * ((2 * 4 ^ t k : ℕ) * (gam k (V k) * X) + (2 * 4 ^ t k : ℕ) * (gam k (V k) * Y) +
          (2 * t k : ℕ) * Zs k) := mul_le_mul_of_nonneg_left ht hG
    _ = (2 * (4 : ℝ) ^ t k) * (G * gam k (V k)) * (TI k + TO k + 2 * FS k + CH k) +
          (2 * t k : ℝ) * (2 + 2 * NK k : ℕ) * (G * ((2 : ℝ) ^ (f k * (2 * (m k + a k))) / 2 ^ k)) := by
        unfold Zs; simp only [X, Y]; push_cast; ring
    _ ≤ (2 * (4 : ℝ) ^ t k) * (2 / ((W k : ℝ) * R k * Real.sqrt ((k : ℝ) + 1))) *
          (TI k + TO k + 2 * FS k + CH k) +
          (2 * t k : ℝ) * (2 + 2 * NK k : ℕ) * (2 / ((W k : ℝ) * R k)) := by
        gcongr
    _ = _ := by field_simp; ring

/-- The grade inflation is cancelled by the width ratio. -/
theorem factor_le (k A : ℕ) (hf : 0 < f k) :
    (4 : ℝ) ^ t k / ((R k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * Real.sqrt ((f k * A : ℕ) + 1) ≤
      2 * Real.sqrt ((A : ℝ) + 1) := by
  have h4 : (4 : ℝ) ^ t k ≤ 2 * Real.sqrt (t k) * (R k : ℝ) :=
    CountingGrades.four_pow_le_real (t k) (t_pos k)
  have hR : 0 < (R k : ℝ) := by exact_mod_cast R_pos k
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hnat : t k * (f k * A + 1) ≤ (A + 1) * (k + 1) := by
    have h1 := low_le_k k
    have h2 := t_le_m k
    unfold low at h1
    have h3 : t k ≤ 2 * (m k + a k) * f k := by nlinarith
    have h5 : t k * (f k * A) ≤ 2 * (m k + a k) * f k * A := by
      calc t k * (f k * A) ≤ (2 * (m k + a k)) * (f k * A) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    nlinarith
  have hsq : Real.sqrt (t k) * Real.sqrt ((f k * A : ℕ) + 1) ≤
      Real.sqrt ((A : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : ((t k * (f k * A + 1) : ℕ) : ℝ) ≤ (((A + 1) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this ⊢; linarith
  calc (4 : ℝ) ^ t k / ((R k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * Real.sqrt ((f k * A : ℕ) + 1)
      ≤ (2 * Real.sqrt (t k) * (R k : ℝ)) / ((R k : ℝ) * Real.sqrt ((k : ℝ) + 1)) *
          Real.sqrt ((f k * A : ℕ) + 1) := by gcongr
    _ = 2 * (Real.sqrt (t k) * Real.sqrt ((f k * A : ℕ) + 1)) / Real.sqrt ((k : ℝ) + 1) := by
        field_simp
    _ ≤ 2 * (Real.sqrt ((A : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1) := by
        gcongr
    _ = 2 * Real.sqrt ((A : ℝ) + 1) := by field_simp

/-- Normalized sums. -/
def TI' (k : ℕ) : ℝ := ∑ i ∈ range (d k), (lvlS k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)
def TO' (k : ℕ) : ℝ := ∑ i ∈ range (d k), (lvlD k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)
def FS' (k : ℕ) : ℝ := (FV k : ℝ) * Real.sqrt (((2 * L k : ℕ) : ℝ) + 1)
def CH' (k : ℕ) : ℝ := (NG k : ℝ) * m k * Real.sqrt (((2 * (a k + 1) : ℕ) : ℝ) + 1)

/-- **The reduction.** Once `f k > 0`:
`weight ≤ (8/W)(TI' + TO' + 2 FS' + CH') + 4t(2 + 2NK)/(W R)`. -/
theorem weight_norm (k : ℕ) (hf : 0 < f k) :
    ((calls k).map fun u => scale u / scale k).sum ≤
      8 / (W k : ℝ) * (TI' k + TO' k + 2 * FS' k + CH' k) +
        4 * (t k : ℝ) * (2 + 2 * NK k : ℕ) / ((W k : ℝ) * R k) := by
  refine (weight_reduce k hf).trans ?_
  set c := (4 : ℝ) ^ t k / ((R k : ℝ) * Real.sqrt ((k : ℝ) + 1))
  have hc : 0 ≤ c := by positivity
  have hTI : c * TI k ≤ 2 * TI' k := by
    unfold TI TI'; rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum; intro i _
    have := factor_le k (Ab k i) hf
    have h0 : (0 : ℝ) ≤ lvlS k i := Nat.cast_nonneg _
    nlinarith
  have hTO : c * TO k ≤ 2 * TO' k := by
    unfold TO TO'; rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum; intro i _
    have := factor_le k (Ab k i) hf
    have h0 : (0 : ℝ) ≤ lvlD k i := Nat.cast_nonneg _
    nlinarith
  have hFS : c * FS k ≤ 2 * FS' k := by
    unfold FS FS'
    have := factor_le k (2 * L k) hf
    have h0 : (0 : ℝ) ≤ FV k := Nat.cast_nonneg _
    rw [shape_L]
    nlinarith
  have hCH : c * CH k ≤ 2 * CH' k := by
    unfold CH CH'
    have := factor_le k (2 * (a k + 1)) hf
    have h0 : (0 : ℝ) ≤ (NG k : ℝ) * m k := by positivity
    nlinarith
  have hW : 0 < (W k : ℝ) := by exact_mod_cast W_pos k
  have : c * (TI k + TO k + 2 * FS k + CH k) ≤ 2 * (TI' k + TO' k + 2 * FS' k + CH' k) := by
    nlinarith
  have h4 : 4 / (W k : ℝ) * c * (TI k + TO k + 2 * FS k + CH k) ≤
      4 / (W k : ℝ) * (2 * (TI' k + TO' k + 2 * FS' k + CH' k)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have : 4 / (W k : ℝ) * (2 * (TI' k + TO' k + 2 * FS' k + CH' k)) =
      8 / (W k : ℝ) * (TI' k + TO' k + 2 * FS' k + CH' k) := by ring
  linarith

end Normal

/-! ## Counting inputs and assembly -/

section Assembly

theorem poly_ge (k : ℕ) : (4 : ℝ) ≤ poly k := by
  unfold poly; push_cast; linarith [(Nat.cast_nonneg (Policy.L k) : (0:ℝ) ≤ _),
    (Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]

theorem t_le_R (k : ℕ) : t k ≤ R k := by
  have h := Nat.choose_le_middle 1 (2 * t k)
  rw [Nat.choose_one_right, show 2 * t k / 2 = t k by omega] at h
  unfold R; omega

theorem NK_le_FV (k : ℕ) : NK k ≤ FV k := by
  unfold NK FV freeVol
  have := List.length_le_sum_of_one_le
  induction ((shape k).keyList (banks k)) with
  | nil => simp
  | cons σ l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ 2 ^ (shape k).ell σ := Nat.one_le_two_pow
    omega

theorem L_sqrt_le (k : ℕ) : Real.sqrt (((2 * L k : ℕ) : ℝ) + 1) ≤ poly k := by
  have hP := poly_ge k
  rw [Real.sqrt_le_left (by linarith)]
  unfold poly; push_cast
  nlinarith [(Nat.cast_nonneg (Policy.L k) : (0:ℝ) ≤ _), (Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]

theorem aux_sqrt_le (k : ℕ) : Real.sqrt (((2 * (a k + 1) : ℕ) : ℝ) + 1) ≤ poly k * 2 ^ beta k := by
  have ha := a_le k
  have hP := poly_ge k
  have h4 : (4 : ℝ) ^ beta k = (2 ^ beta k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hb1 : (1 : ℝ) ≤ 2 ^ beta k := one_le_pow₀ (by norm_num)
  rw [Real.sqrt_le_left (by positivity)]
  have haR : (a k : ℝ) ≤ L k * 4 ^ beta k + L k := by exact_mod_cast ha
  have hL : (L k : ℝ) + 4 ≤ poly k := by
    unfold poly; push_cast; linarith [(Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]
  have hL0 : (0 : ℝ) ≤ L k := Nat.cast_nonneg _
  push_cast
  rw [mul_pow, ← h4]
  have h41 : (1 : ℝ) ≤ 4 ^ beta k := by rw [h4]; nlinarith
  have hq : 4 * (L k : ℝ) + 3 ≤ poly k ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ 4 ^ beta k by positivity)
  nlinarith

/-- Real form of the squared level bound. -/
theorem lvl_real (k i N : ℕ)
    (hsq : N ^ 2 * (Ab k i + 1) ≤ (W k * CountingLabels.Pn k ^ (7 * (i + 1) + 1) * 2 ^ beta k) ^ 2) :
    (N : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤ W k * poly k ^ (8 * (i + 1)) * 2 ^ beta k := by
  have hP : poly k = (CountingLabels.Pn k : ℝ) := by unfold poly CountingLabels.Pn; rfl
  have hP1 : (1 : ℝ) ≤ poly k := by have := poly_ge k; linarith
  have hR : ((N : ℝ)) ^ 2 * ((Ab k i : ℝ) + 1) ≤
      ((W k : ℝ) * poly k ^ (7 * (i + 1) + 1) * 2 ^ beta k) ^ 2 := by
    rw [hP]; exact_mod_cast hsq
  have h0 : (0 : ℝ) ≤ (W k : ℝ) * poly k ^ (7 * (i + 1) + 1) * 2 ^ beta k := by
    have := poly_ge k; positivity
  have hs := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_sq h0, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)] at hs
  refine hs.trans ?_
  have hW : (0 : ℝ) ≤ W k := Nat.cast_nonneg _
  have : poly k ^ (7 * (i + 1) + 1) ≤ poly k ^ (8 * (i + 1)) := pow_le_pow_right₀ hP1 (by omega)
  gcongr

/-- Tree level sizes (§9 of the note): with `P = poly k`, for `i < d`,
`|level srcOK (i+1)| · √(Ab_i + 1) ≤ W · P^(8(i+1)) · 2^β`. -/
theorem lvlS_le (k i : ℕ) (hi : i < d k) :
    (lvlS k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤ W k * poly k ^ (8 * (i + 1)) * 2 ^ beta k := by
  apply lvl_real
  have hN := CountingLabels.level_mul_le k i (fun j s => s + Shape.target ((shape k).size j) s)
    (Shape.srcOK (shape k) (banks k)) (fun j c v => rfl) (CountingLabels.block_sum_src k)
  exact CountingLabels.level_sq_le k i hi _ hN

/-- The egress analogue of `lvlS_le`. -/
theorem lvlD_le (k i : ℕ) (hi : i < d k) :
    (lvlD k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤ W k * poly k ^ (8 * (i + 1)) * 2 ^ beta k := by
  apply lvl_real
  have hN := CountingLabels.level_mul_le k i (fun j s => Shape.target ((shape k).size j) s)
    (Shape.dstOK (shape k) (banks k)) (fun j c v => rfl) (CountingLabels.block_sum_dst k)
  exact CountingLabels.level_sq_le k i hi _ hN

/-- Charged groups (§12): `|chargedGroups| · m ≤ W` (`CountingLabels.NGm_le`). -/
theorem NGm_le (k : ℕ) : (NG k : ℝ) * m k ≤ W k := by
  have := CountingLabels.NGm_le k
  unfold NG
  exact_mod_cast this

theorem tree_sum_le (k : ℕ) (hlv : ∀ i < d k, (lvlS k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤
      W k * poly k ^ (8 * (i + 1)) * 2 ^ beta k) :
    TI' k ≤ W k * poly k ^ (8 * d k + 1) * 2 ^ beta k := by
  have hP := poly_ge k
  have hd : (d k : ℝ) ≤ poly k := by
    have : d k ≤ L k := InputsWidth.shape_d_le k
    unfold poly; push_cast
    have : (d k : ℝ) ≤ L k := by exact_mod_cast this
    linarith [(Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]
  have hW : (0 : ℝ) ≤ W k := Nat.cast_nonneg _
  unfold TI'
  calc ∑ i ∈ range (d k), (lvlS k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)
      ≤ ∑ _i ∈ range (d k), (W k : ℝ) * poly k ^ (8 * d k) * 2 ^ beta k := by
        apply sum_le_sum; intro i hi
        have hi' := mem_range.mp hi
        refine (hlv i hi').trans ?_
        gcongr
        · linarith
        · omega
    _ = (d k : ℝ) * ((W k : ℝ) * poly k ^ (8 * d k) * 2 ^ beta k) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ poly k * ((W k : ℝ) * poly k ^ (8 * d k) * 2 ^ beta k) := by gcongr
    _ = _ := by ring

theorem tree_sum_le' (k : ℕ) (hlv : ∀ i < d k, (lvlD k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤
      W k * poly k ^ (8 * (i + 1)) * 2 ^ beta k) :
    TO' k ≤ W k * poly k ^ (8 * d k + 1) * 2 ^ beta k := by
  have hP := poly_ge k
  have hd : (d k : ℝ) ≤ poly k := by
    have : d k ≤ L k := InputsWidth.shape_d_le k
    unfold poly; push_cast
    have : (d k : ℝ) ≤ L k := by exact_mod_cast this
    linarith [(Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]
  have hW : (0 : ℝ) ≤ W k := Nat.cast_nonneg _
  unfold TO'
  calc ∑ i ∈ range (d k), (lvlD k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)
      ≤ ∑ _i ∈ range (d k), (W k : ℝ) * poly k ^ (8 * d k) * 2 ^ beta k := by
        apply sum_le_sum; intro i hi
        have hi' := mem_range.mp hi
        refine (hlv i hi').trans ?_
        gcongr
        · linarith
        · omega
    _ = (d k : ℝ) * ((W k : ℝ) * poly k ^ (8 * d k) * 2 ^ beta k) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ poly k * ((W k : ℝ) * poly k ^ (8 * d k) * 2 ^ beta k) := by gcongr
    _ = _ := by ring

/-- **`weight_le` from the free-volume bound.** The hypothesis holds with `c₀ = 2` for the
coset plan (`FreeVolume.FV_le`). -/
theorem weight_le_of_freeVol (c₀ : ℕ)
    (hfree : ∀ᶠ k : ℕ in atTop, (FV k : ℝ) ≤ W k * poly k ^ (c₀ * (d k + 1)) * 2 ^ beta k) :
    ∃ c : ℕ, ∀ᶠ k : ℕ in atTop,
      ((calls k).map fun u => scale u / scale k).sum ≤
        poly k ^ (c * (d k + 1)) * (2 : ℝ) ^ beta k := by
  refine ⟨c₀ + 12, ?_⟩
  filter_upwards [hfree, eventually_f_pos] with k hF hf
  have hred := weight_norm k hf
  set P := poly k
  have hP := poly_ge k
  have hP1 : (1 : ℝ) ≤ P := by linarith
  set B2 : ℝ := (2 : ℝ) ^ beta k
  have hB : (1 : ℝ) ≤ B2 := one_le_pow₀ (by norm_num)
  have hW : (1 : ℝ) ≤ W k := by exact_mod_cast W_pos k
  have hW0 : (0 : ℝ) < W k := by linarith
  set E := (c₀ + 9) * (d k + 1) with hE
  have hE1 : P ^ (8 * d k + 1) ≤ P ^ E := pow_le_pow_right₀ hP1 (by rw [hE]; nlinarith)
  have hE2 : P ^ (c₀ * (d k + 1) + 1) ≤ P ^ E := pow_le_pow_right₀ hP1 (by rw [hE]; nlinarith)
  have hE3 : P ^ (c₀ * (d k + 1)) ≤ P ^ E := pow_le_pow_right₀ hP1 (by rw [hE]; nlinarith)
  have hE4 : P ≤ P ^ E := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ E := pow_le_pow_right₀ hP1 (by rw [hE]; nlinarith)
  have hE0 : (1 : ℝ) ≤ P ^ E := one_le_pow₀ hP1
  -- the four normalized sums
  have hTI : TI' k ≤ W k * P ^ (8 * d k + 1) * B2 := tree_sum_le k (fun i hi => lvlS_le k i hi)
  have hTO : TO' k ≤ W k * P ^ (8 * d k + 1) * B2 := tree_sum_le' k (fun i hi => lvlD_le k i hi)
  have hFS : FS' k ≤ W k * P ^ (c₀ * (d k + 1) + 1) * B2 := by
    unfold FS'
    have := L_sqrt_le k
    have h0 : (0 : ℝ) ≤ FV k := Nat.cast_nonneg _
    calc (FV k : ℝ) * Real.sqrt (((2 * L k : ℕ) : ℝ) + 1) ≤ (W k * P ^ (c₀ * (d k + 1)) * B2) * P :=
          mul_le_mul hF this (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hCH : CH' k ≤ W k * P * B2 := by
    unfold CH'
    have h1 := NGm_le k
    have h2 := aux_sqrt_le k
    have h0 : (0 : ℝ) ≤ (NG k : ℝ) * m k := by positivity
    calc (NG k : ℝ) * m k * Real.sqrt (((2 * (a k + 1) : ℕ) : ℝ) + 1) ≤ (W k : ℝ) * (P * B2) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : 8 / (W k : ℝ) * (TI' k + TO' k + 2 * FS' k + CH' k) ≤ 48 * P ^ E * B2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hW0]
    have : TI' k + TO' k + 2 * FS' k + CH' k ≤ W k * (6 * P ^ E) * B2 := by
      have a1 : (W k : ℝ) * P ^ (8 * d k + 1) * B2 ≤ W k * P ^ E * B2 := by gcongr
      have a2 : (W k : ℝ) * P ^ (c₀ * (d k + 1) + 1) * B2 ≤ W k * P ^ E * B2 := by gcongr
      have a3 : (W k : ℝ) * P * B2 ≤ W k * P ^ E * B2 := by gcongr
      have a4 : (0 : ℝ) ≤ W k * P ^ E * B2 := by positivity
      linarith
    have a5 : (W k : ℝ) * (6 * P ^ E) * B2 * 8 = 48 * P ^ E * B2 * W k := by ring
    linarith
  -- sentinels
  have hsent : 4 * (t k : ℝ) * (2 + 2 * NK k : ℕ) / ((W k : ℝ) * R k) ≤ 16 * P ^ E * B2 := by
    have hR : (0 : ℝ) < R k := by exact_mod_cast R_pos k
    have htR : (t k : ℝ) ≤ R k := by exact_mod_cast t_le_R k
    have hNK : (NK k : ℝ) ≤ FV k := by exact_mod_cast NK_le_FV k
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have hone : (1 : ℝ) ≤ W k * P ^ E * B2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hW hE0) hB
    have hFV : (FV k : ℝ) ≤ W k * P ^ E * B2 := hF.trans (by gcongr)
    have hA : (2 : ℝ) + 2 * NK k ≤ 4 * (W k * P ^ E * B2) := by linarith
    have h2 : (0 : ℝ) ≤ t k := Nat.cast_nonneg _
    calc 4 * (t k : ℝ) * (2 + 2 * NK k) ≤ 4 * (R k : ℝ) * (4 * (W k * P ^ E * B2)) := by
          apply mul_le_mul (by linarith) hA (by positivity) (by positivity)
      _ = 16 * P ^ E * B2 * (W k * R k) := by ring
  have hP3 : (64 : ℝ) ≤ P ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hP 3
    norm_num at this; linarith
  calc ((calls k).map fun u => scale u / scale k).sum
      ≤ 48 * P ^ E * B2 + 16 * P ^ E * B2 := by linarith
    _ = 64 * P ^ E * B2 := by ring
    _ ≤ P ^ 3 * P ^ E * B2 := by gcongr
    _ = P ^ (E + 3) * B2 := by ring
    _ ≤ P ^ ((c₀ + 12) * (d k + 1)) * B2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by rw [hE]; nlinarith)) (by positivity)

end Assembly

end
end Multiscale.InputsWeight


