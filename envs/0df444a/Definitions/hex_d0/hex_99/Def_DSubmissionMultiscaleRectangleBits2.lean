-- Prove2me | Definitions.hex_d0.hex_99.Def_DSubmissionMultiscaleRectangleBits2
-- name    : DSubmissionMultiscaleRectangleBits2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:57:15.227214+00:00
-- url     : https://prove2.me/theorems/d09994d1-f2e1-56aa-97fe-64f0b31f95ba
-- title:
--   D module Submission.Multiscale.RectangleBits
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_39.hex_0f.Def_DSubmissionMultiscaleComposite2
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport
import Definitions.hex_5f.hex_c9.Def_DSubmissionMultiscaleTwoStage
import Definitions.hex_43.hex_20.Def_DSubmissionMultiscaleRectangleAction
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
import Definitions.hex_7b.hex_92.Def_DSubmissionMultiscaleEndpointHalves2
import Definitions.hex_d6.hex_09.Def_DSubmissionMultiscaleLabelFrames2

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The physical kernel of one free rectangle pair

The rectangle's endpoint charts and query routes are signed `ColumnChart`s
lifted from column maps built out of four endpoint halves. The ingress tree
contributes a partial Walsh along the source tree bits, and the egress tree
one along the destination tree bits. Combined with the rectangle
coefficient `RectangleAction.coeff`, the root and final aux chirps, and
transported to packed addresses, this is `2^((a+1)f)` times the crossed
bundle. The halves are abstract here. Their address-level pair identity
(`Composite.pair`, or the plain analogue) and the tree-axis properties of
their charts are hypotheses. -/

namespace Multiscale.RectangleBits
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart Multiscale.Shape Multiscale.Transport
open AdaptiveDFT.PairedWalshProduct (Address left right PackedHalf)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open AdaptiveDFT.BundleFiberSemantics (entry)
noncomputable section

variable {Sym : Type} [Fintype Sym] [DecidableEq Sym] {S : Shape} {m f : ℕ}

theorem chart_bijective (E : Half S.Sym S.auxDim) : Function.Bijective (E.chart (m := m)) := by
  have hinj : Function.Injective (E.chart (m := m)) := by
    intro ζ ζ' h
    have hq : ∀ k : Fin m, ζ (.inl k) = ζ' (.inl k) := fun k => congrFun h (.inl k)
    have ha : E.e (fun i => ζ (.inr i)) = E.e (fun i => ζ' (.inr i)) :=
      funext fun i => congrFun h (.inr i)
    have ha' := E.e_bijective.1 ha
    funext ω
    cases ω with
    | inl k => exact hq k
    | inr i => exact congrFun ha' i
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- A pair of half maps as a column-pair equivalence. -/
def pairEquiv (gL gR : Half.Phys m S.auxDim → Half.Phys m S.auxDim)
    (hL : Function.Bijective gL) (hR : Function.Bijective gR) :
    Pair m S.auxDim ≃ Pair m S.auxDim :=
  Equiv.prodCongr (Equiv.ofBijective gL hL) (Equiv.ofBijective gR hR)

/-- The unsigned endpoint chart of a pair of halves. -/
def endpointChart (EL ER : Half S.Sym S.auxDim) :
    AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * (m + S.auxDim))) :=
  ColumnChart.chart (colMap (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER)))
    (fun _ => 0)

/-- Source route column map. -/
def srcRoutePair (EL ER : Half S.Sym S.auxDim) (j : Fin m) (p : Pair m S.auxDim) : Pair m S.auxDim :=
  (route EL j p.1, route ER j p.2)

/-- Destination route column map: ambient vectors swap halves, spectators stay. -/
def dstRoutePair (EL ER : Half S.Sym S.auxDim) (j : Fin m) (p : Pair m S.auxDim) : Pair m S.auxDim :=
  (enc j (Half.spect j p.1) (kap ER j p.2), enc j (Half.spect j p.2) (kap EL j p.1))

/-- Column route sign, including the query chirp. -/
def routeSignCol (EL ER : Half S.Sym S.auxDim) (j : Fin m) (p : Pair m S.auxDim) : F :=
  EL.σ j p.1 + ER.σ j p.2 + p.1 (.inl j) * p.2 (.inl j)

def srcRoute (EL ER : Half S.Sym S.auxDim) (j : Fin m) (h : Function.Bijective (srcRoutePair EL ER j)) :
    AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * (m + S.auxDim))) :=
  ColumnChart.chart (colMap (Equiv.ofBijective _ h)) (routeSignCol EL ER j ∘ colSplit)

def dstRoute (EL ER : Half S.Sym S.auxDim) (j : Fin m) (h : Function.Bijective (dstRoutePair EL ER j)) :
    AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * (m + S.auxDim))) :=
  ColumnChart.chart (colMap (Equiv.ofBijective _ h)) (routeSignCol EL ER j ∘ colSplit)

/-- Picks on the aux axes of every half. -/
def auxPick {a : ℕ} (P : Fin a → Prop) [DecidablePred P] (_ : Bool) : Fin m ⊕ Fin a → Bool
  | .inl _ => false
  | .inr i => decide (P i)

/-- The endpoint bundle picks the aux axes `[0, h)` of every half. -/
theorem bundle_pick (h : ℕ) (hspan : m + h ≤ m + S.auxDim)
    (k : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f) :
    AdaptiveDFT.FreeBundleSemantics.pick (m + S.auxDim) m h (bitIndex k) =
      pkAt (auxPick (m := m) (fun i : Fin S.auxDim => i.val < h)) k := by
  have hlen : (AdaptiveDFT.FreeRectangleEndpointsRAM.flags (m + S.auxDim) m h).len =
      2 * (m + S.auxDim) := by
    simp [AdaptiveDFT.FreeRectangleEndpointsRAM.flags, AdaptiveDFT.LinearBundleAxesRAM.table]
  unfold AdaptiveDFT.FreeBundleSemantics.pick AdaptiveDFT.LinearBundleRAM.selected
  rw [hlen]
  refine periodic_pick (fun i =>
    decide ((AdaptiveDFT.FreeRectangleEndpointsRAM.flags (m + S.auxDim) m h).look i 0 ≠ 0)) _ ?_ k
  intro b ω
  have hlt := (pos m S.auxDim b ω).isLt
  simp only [AdaptiveDFT.FreeRectangleEndpointsRAM.flags, AdaptiveDFT.LinearBundleAxesRAM.table,
    OAI.PowerSaving.Tape.look_tab, if_pos hlt, ne_eq]
  cases ω with
  | inl q =>
    have hv : (pos m S.auxDim b (.inl q)).val % (m + S.auxDim) = q.val := by
      simp only [pos]; split <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt (show q.val < m + S.auxDim by omega)]
    simp only [hv, auxPick]
    have := q.isLt
    have h1 := AdaptiveDFT.LinearBundleAxesRAM.flag_on m h (m + S.auxDim) q.val
    rw [decide_eq_false_iff_not, not_not]
    by_contra hc
    have := h1.mp hc
    omega
  | inr i =>
    have hv : (pos m S.auxDim b (.inr i)).val % (m + S.auxDim) = m + i.val := by
      simp only [pos]; split <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt (show m + i.val < m + S.auxDim by omega)]
    simp only [hv, auxPick]
    have := i.isLt
    have h1 := AdaptiveDFT.LinearBundleAxesRAM.flag_on m h (m + S.auxDim) (m + i.val)
    rw [decide_eq_decide, ← ne_eq, h1]
    omega


/-! ## Helpers for the kernel -/

section KernelHelpers

/-- Bit positions of address coordinates (copied from the private `bitEquiv` of `Transport`). -/
def bitEq (m a f : ℕ) : PackedHalf m a f ⊕ PackedHalf m a f ≃ Fin (f * (2 * (m + a))) :=
  (Equiv.sumCongr (AdaptiveDFT.PackedWalshGauge.untag m a f) (AdaptiveDFT.PackedWalshGauge.untag m a f)).trans
    ((AdaptiveDFT.PackedWalshGauge.axis (m + a) f).trans (finCongr (mul_comm ..)))

theorem orig_symm {a : ℕ} (x : Address (PackedHalf m a f)) (i : Fin (f * (2 * (m + a)))) :
    original m a f x i = x ((bitEq m a f).symm i) := rfl

theorem orig_at {a : ℕ} (x : Address (PackedHalf m a f)) (k : PackedHalf m a f ⊕ PackedHalf m a f) :
    original m a f x (bitEq m a f k) = x k := by
  rw [orig_symm, Equiv.symm_apply_apply]

theorem bitEq_val {a : ℕ} (k : PackedHalf m a f ⊕ PackedHalf m a f) :
    (bitEq m a f k).val = bitIndex k := by
  rcases k with ⟨c, ω⟩ | ⟨c, ω⟩
  · have h := AdaptiveDFT.PackedWalshGauge.axis_left (m + a) f c (finSumFinEquiv ω)
    simp only [bitEq, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finCongr_apply,
      Fin.val_cast, AdaptiveDFT.PackedWalshGauge.untag, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq]
    rw [h]
    cases ω <;> simp [pos, bitIndex]
  · have h := AdaptiveDFT.PackedWalshGauge.axis_right (m + a) f c (finSumFinEquiv ω)
    simp only [bitEq, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finCongr_apply,
      Fin.val_cast, AdaptiveDFT.PackedWalshGauge.untag, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq]
    rw [h]
    cases ω <;> simp [pos, bitIndex] <;> omega

theorem signed_val (x : F) : AdaptiveDFT.FreeRectangleEndpointsRAM.signed x.val 1 = sign x := by
  rcases bit_cases x with rfl | rfl
  · rfl
  · have h1 : (1 : F).val = 1 := rfl
    simp [AdaptiveDFT.FreeRectangleEndpointsRAM.signed, sign, h1]

theorem signedValue_eq (b : ℕ) (v : ℂ) :
    AdaptiveDFT.FreeQueryMixingRAM.signedValue b v = AdaptiveDFT.FreeRectangleEndpointsRAM.signed b 1 * v := by
  unfold AdaptiveDFT.FreeQueryMixingRAM.signedValue AdaptiveDFT.FreeRectangleEndpointsRAM.signed
  split <;> ring

theorem entry_congr {k : ℕ} (p q : ℕ → Bool) (h : ∀ i : Fin k, p i.val = q i.val) (y x : Bits k) :
    entry p y x = entry q y x := by
  unfold entry
  simp only [h]

open Classical in
theorem entryAt_auxPick (P : Fin S.auxDim → Prop) [DecidablePred P] (y x : Addr S m f) :
    entryAt (auxPick (m := m) P) y x = addrEntry P y x := by
  have h : ∀ k : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f,
      (pkAt (auxPick (m := m) P) k = true) ↔ pickAt P k := by
    rintro (⟨c, ω | ω⟩ | ⟨c, ω | ω⟩) <;> simp [pkAt, auxPick, pickAt]
  unfold entryAt addrEntry
  have h' : ∀ k, (pkAt (auxPick (m := m) P) k = false) ↔ ¬ pickAt P k := fun k => by
    rw [← h k]; simp
  exact if_congr (forall_congr' fun k => imp_congr_left (h' k))
    (congrArg sign (Finset.sum_congr rfl fun k _ => if_congr (h k) rfl rfl)) rfl

theorem colwise_pair (EL ER : Half S.Sym S.auxDim) (x : Addr S m f) :
    colwise (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER)) x =
      chartMap EL ER x := by
  funext k
  rcases k with ⟨c, ω⟩ | ⟨c, ω⟩ <;> rfl

theorem colwise_src (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (srcRoutePair EL ER j)) (x : Addr S m f) :
    colwise (Equiv.ofBijective _ h) x = routeS EL ER j x := by
  funext k
  rcases k with ⟨c, ω⟩ | ⟨c, ω⟩ <;> rfl

theorem colwise_dst (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (dstRoutePair EL ER j)) (x : Addr S m f) :
    colwise (Equiv.ofBijective _ h) x = routeD EL ER j x := by
  funext k
  rcases k with ⟨c, ω⟩ | ⟨c, ω⟩ <;> rfl

theorem signOf_route (EL ER : Half S.Sym S.auxDim) (j : Fin m) (x : Addr S m f) :
    ColumnChart.signOf (f := f) (routeSignCol EL ER j ∘ colSplit) (original m S.auxDim f x) =
      routeSign EL ER j x := by
  rw [signOf_original]
  rfl

theorem wordAt_endpoint (EL ER : Half S.Sym S.auxDim) (x : Addr S m f) :
    AdaptiveDFT.ChargedBundleSemantics.wordAt (endpointChart (f := f) (m := m) EL ER)
      (original m S.auxDim f x) = original m S.auxDim f (chartMap EL ER x) := by
  rw [endpointChart, ColumnChart.wordAt_chart, lift_original, colwise_pair]

theorem code_endpoint (EL ER : Half S.Sym S.auxDim) (w : Bits (f * (2 * (m + S.auxDim)))) :
    AdaptiveDFT.FreeRectangleEndpointsRAM.signed
      (AdaptiveDFT.ChargedBundleSemantics.code (endpointChart (f := f) (m := m) EL ER) w).2 1 = 1 := by
  rw [endpointChart, ColumnChart.code_chart]
  simp [ColumnChart.signOf, AdaptiveDFT.FreeRectangleEndpointsRAM.signed]

theorem wordAt_src (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (srcRoutePair EL ER j)) (x : Addr S m f) :
    AdaptiveDFT.ChargedBundleSemantics.wordAt (srcRoute (f := f) EL ER j h)
      (original m S.auxDim f x) = original m S.auxDim f (routeS EL ER j x) := by
  rw [srcRoute, ColumnChart.wordAt_chart, lift_original, colwise_src]

theorem wordAt_dst (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (dstRoutePair EL ER j)) (x : Addr S m f) :
    AdaptiveDFT.ChargedBundleSemantics.wordAt (dstRoute (f := f) EL ER j h)
      (original m S.auxDim f x) = original m S.auxDim f (routeD EL ER j x) := by
  rw [dstRoute, ColumnChart.wordAt_chart, lift_original, colwise_dst]

theorem code_src (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (srcRoutePair EL ER j)) (x : Addr S m f) :
    AdaptiveDFT.FreeRectangleEndpointsRAM.signed
      (AdaptiveDFT.ChargedBundleSemantics.code (srcRoute (f := f) EL ER j h)
        (original m S.auxDim f x)).2 1 = sign (routeSign EL ER j x) := by
  rw [srcRoute, ColumnChart.code_chart, signOf_route, signed_val]

theorem code_dst (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (dstRoutePair EL ER j)) (x : Addr S m f) :
    AdaptiveDFT.FreeRectangleEndpointsRAM.signed
      (AdaptiveDFT.ChargedBundleSemantics.code (dstRoute (f := f) EL ER j h)
        (original m S.auxDim f x)).2 1 = sign (routeSign EL ER j x) := by
  rw [dstRoute, ColumnChart.code_chart, signOf_route, signed_val]

theorem keep_bits (EL ER : Half S.Sym S.auxDim) (T : Fin S.auxDim → Prop) [DecidablePred T]
    (Q : ℕ → Bool) (hQ : ∀ κ, Q (bitIndex (f := f) κ) = pkAt (auxPick (m := m) T) κ)
    (keep : ∀ (E : Half S.Sym S.auxDim), (E = EL ∨ E = ER) → ∀ x i, T i → E.e x i = x i)
    (x : Bits (f * (2 * (m + S.auxDim)))) (i : Fin (f * (2 * (m + S.auxDim)))) (hi : Q i.val = true) :
    ColumnChart.lift (f := f)
      (colMap (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER))) x i = x i := by
  obtain ⟨X, rfl⟩ := (original m S.auxDim f).surjective x
  obtain ⟨κ, rfl⟩ := (bitEq m S.auxDim f).surjective i
  rw [bitEq_val, hQ] at hi
  rw [lift_original, orig_at, orig_at, colwise_pair]
  rcases κ with ⟨c, ω | t⟩ | ⟨c, ω | t⟩
  · simp [pkAt, auxPick] at hi
  · have ht : T t := by simpa [pkAt, auxPick] using hi
    exact keep EL (.inl rfl) _ t ht
  · simp [pkAt, auxPick] at hi
  · have ht : T t := by simpa [pkAt, auxPick] using hi
    exact keep ER (.inr rfl) _ t ht

theorem dep_bits (EL ER : Half S.Sym S.auxDim) (T : Fin S.auxDim → Prop) [DecidablePred T]
    (Q : ℕ → Bool) (hQ : ∀ κ, Q (bitIndex (f := f) κ) = pkAt (auxPick (m := m) T) κ)
    (dep : ∀ (E : Half S.Sym S.auxDim), (E = EL ∨ E = ER) → ∀ x x',
      (∀ i, ¬ T i → x i = x' i) → ∀ i, ¬ T i → E.e x i = E.e x' i)
    (x x' : Bits (f * (2 * (m + S.auxDim))))
    (hx : ∀ i : Fin (f * (2 * (m + S.auxDim))), Q i.val = false → x i = x' i)
    (i : Fin (f * (2 * (m + S.auxDim)))) (hi : Q i.val = false) :
    ColumnChart.lift (f := f)
      (colMap (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER))) x i =
    ColumnChart.lift (f := f)
      (colMap (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER))) x' i := by
  obtain ⟨X, rfl⟩ := (original m S.auxDim f).surjective x
  obtain ⟨X', rfl⟩ := (original m S.auxDim f).surjective x'
  obtain ⟨κ, rfl⟩ := (bitEq m S.auxDim f).surjective i
  have hX : ∀ κ', pkAt (auxPick (m := m) T) κ' = false → X κ' = X' κ' := fun κ' h => by
    have := hx (bitEq m S.auxDim f κ') (by rw [bitEq_val, hQ]; exact h)
    rwa [orig_at, orig_at] at this
  rw [bitEq_val, hQ] at hi
  rw [lift_original, lift_original, orig_at, orig_at, colwise_pair, colwise_pair]
  rcases κ with ⟨c, ω | t⟩ | ⟨c, ω | t⟩
  · exact hX _ (by simp [pkAt, auxPick])
  · have ht : ¬ T t := by simpa [pkAt, auxPick] using hi
    exact dep EL (.inl rfl) _ _ (fun i' hi' => hX (.inl (c, .inr i')) (by simp [pkAt, auxPick, hi'])) t ht
  · exact hX _ (by simp [pkAt, auxPick])
  · have ht : ¬ T t := by simpa [pkAt, auxPick] using hi
    exact dep ER (.inr rfl) _ _ (fun i' hi' => hX (.inr (c, .inr i')) (by simp [pkAt, auxPick, hi'])) t ht

theorem prep (T : Fin S.auxDim → Prop) [DecidablePred T] (h0 : ℕ)
    (hspan : m + h0 ≤ m + S.auxDim) (QB : ℕ → Bool)
    (hQ : ∀ κ, QB (bitIndex (f := f) κ) = pkAt (auxPick (m := m) T) κ)
    (hdis : ∀ i, T i → h0 ≤ i.val)
    (pick : Fin S.auxDim → Prop) [DecidablePred pick] (hpick : ∀ i, pick i ↔ (i.val < h0 ∨ T i)) :
    let P := AdaptiveDFT.FreeBundleSemantics.pick (m + S.auxDim) m h0
    (∀ κ, (fun i => QB i && !P i) (bitIndex (f := f) κ) = pkAt (auxPick (m := m) T) κ) ∧
    (∀ κ, (fun i => P i || (QB i && !P i)) (bitIndex (f := f) κ) = pkAt (auxPick (m := m) pick) κ) ∧
    (∀ i : Fin (f * (2 * (m + S.auxDim))), QB i.val = (fun i => QB i && !P i) i.val) := by
  intro P
  have hP : ∀ κ, P (bitIndex (f := f) κ) = pkAt (auxPick (m := m) (fun i : Fin S.auxDim => i.val < h0)) κ :=
    bundle_pick h0 hspan
  have h1 : ∀ κ, (fun i => QB i && !P i) (bitIndex (f := f) κ) = pkAt (auxPick (m := m) T) κ := by
    have key : ∀ t : Fin S.auxDim, (decide (T t) && !decide (t.val < h0)) = decide (T t) := by
      intro t
      by_cases ht : T t
      · have := hdis t ht
        simp [ht]; omega
      · simp [ht]
    intro κ
    simp only [hP, hQ]
    rcases κ with ⟨c, ω | t⟩ | ⟨c, ω | t⟩ <;> simp only [pkAt, auxPick, Bool.false_and, key]
  refine ⟨h1, fun κ => ?_, fun i => ?_⟩
  · simp only at h1 ⊢
    rw [h1 κ, hP]
    rcases κ with ⟨c, ω | t⟩ | ⟨c, ω | t⟩ <;> simp [pkAt, auxPick, hpick]
  · obtain ⟨κ, rfl⟩ := (bitEq m S.auxDim f).surjective i
    rw [bitEq_val, h1, hQ]

theorem side_dst (EL ER : Half S.Sym S.auxDim) (T : Fin S.auxDim → Prop) [DecidablePred T]
    (h0 : ℕ) (hspan : m + h0 ≤ m + S.auxDim) (QB : ℕ → Bool)
    (hQ : ∀ κ, QB (bitIndex (f := f) κ) = pkAt (auxPick (m := m) T) κ)
    (hdis : ∀ i, T i → h0 ≤ i.val)
    (pick : Fin S.auxDim → Prop) [DecidablePred pick] (hpick : ∀ i, pick i ↔ (i.val < h0 ∨ T i))
    (keep : ∀ (E : Half S.Sym S.auxDim), (E = EL ∨ E = ER) → ∀ x i, T i → E.e x i = x i)
    (dep : ∀ (E : Half S.Sym S.auxDim), (E = EL ∨ E = ER) → ∀ x x',
      (∀ i, ¬ T i → x i = x' i) → ∀ i, ¬ T i → E.e x i = E.e x' i)
    (y w : Addr S m f) :
    ∑ y' : Bits (f * (2 * (m + S.auxDim))), entry QB (original m S.auxDim f y) y' *
      entry (AdaptiveDFT.FreeBundleSemantics.pick (m + S.auxDim) m h0)
        (ColumnChart.lift (f := f)
          (colMap (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER))) y')
        (original m S.auxDim f w) =
    addrEntry pick (chartMap EL ER y) w := by
  obtain ⟨h1, h2, h3⟩ := prep T h0 hspan QB hQ hdis pick hpick
  simp_rw [entry_congr (k := f * (2 * (m + S.auxDim))) QB
    (fun i => QB i && !(AdaptiveDFT.FreeBundleSemantics.pick (m + S.auxDim) m h0) i) h3]
  rw [TwoStage.two_stage_dst _ _ (fun i hi => by simp [hi]) _
    (keep_bits EL ER T _ h1 keep) (dep_bits EL ER T _ h1 dep),
    lift_original, colwise_pair, entry_original _ _ h2, entryAt_auxPick]

theorem side_src (EL ER : Half S.Sym S.auxDim) (T : Fin S.auxDim → Prop) [DecidablePred T]
    (h0 : ℕ) (hspan : m + h0 ≤ m + S.auxDim) (QB : ℕ → Bool)
    (hQ : ∀ κ, QB (bitIndex (f := f) κ) = pkAt (auxPick (m := m) T) κ)
    (hdis : ∀ i, T i → h0 ≤ i.val)
    (pick : Fin S.auxDim → Prop) [DecidablePred pick] (hpick : ∀ i, pick i ↔ (i.val < h0 ∨ T i))
    (keep : ∀ (E : Half S.Sym S.auxDim), (E = EL ∨ E = ER) → ∀ x i, T i → E.e x i = x i)
    (dep : ∀ (E : Half S.Sym S.auxDim), (E = EL ∨ E = ER) → ∀ x x',
      (∀ i, ¬ T i → x i = x' i) → ∀ i, ¬ T i → E.e x i = E.e x' i)
    (w x0 : Addr S m f) :
    ∑ x : Bits (f * (2 * (m + S.auxDim))),
      entry (AdaptiveDFT.FreeBundleSemantics.pick (m + S.auxDim) m h0) (original m S.auxDim f w)
        (ColumnChart.lift (f := f)
          (colMap (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER))) x) *
      entry QB x (original m S.auxDim f x0) =
    addrEntry pick w (chartMap EL ER x0) := by
  obtain ⟨h1, h2, h3⟩ := prep T h0 hspan QB hQ hdis pick hpick
  simp_rw [entry_congr (k := f * (2 * (m + S.auxDim))) QB
    (fun i => QB i && !(AdaptiveDFT.FreeBundleSemantics.pick (m + S.auxDim) m h0) i) h3]
  rw [TwoStage.two_stage _ _ (fun i hi => by simp [hi]) _
    (keep_bits EL ER T _ h1 keep) (dep_bits EL ER T _ h1 dep),
    lift_original, colwise_pair, entry_original _ _ h2, entryAt_auxPick]

theorem reorg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : α → ℂ) (B : α → γ → ℂ) (C : γ → β → ℂ) (D : β → ℂ) (u v : γ → ℂ) :
    ∑ a, ∑ b, A a * (∑ z, u z * B a z * (v z * C z b)) * D b =
      ∑ z, u z * v z * (∑ a, A a * B a z) * (∑ b, C z b * D b) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  symm
  calc _ = ∑ z, ∑ a, ∑ b, u z * v z * (A a * B a z) * (C z b * D b) :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ a, ∑ z, ∑ b, u z * v z * (A a * B a z) * (C z b * D b) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ z, u z * v z * (A a * B a z) * (C z b * D b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun z _ => by ring

theorem wordAt_endpoint' (EL ER : Half S.Sym S.auxDim) (w : Bits (f * (2 * (m + S.auxDim)))) :
    AdaptiveDFT.ChargedBundleSemantics.wordAt (endpointChart (f := f) (m := m) EL ER) w =
      ColumnChart.lift (f := f)
        (colMap (pairEquiv EL.chart ER.chart (chart_bijective EL) (chart_bijective ER))) w := by
  rw [endpointChart, ColumnChart.wordAt_chart]

theorem zsrc (SL SR DL DR : Half S.Sym S.auxDim) (j : Fin m)
    (hrs : Function.Bijective (srcRoutePair SL SR j))
    (hrd : Function.Bijective (dstRoutePair DL DR j))
    (hRS : Function.Bijective (routeS (f := f) SL SR j)) (w : Addr S m f) :
    (AdaptiveDFT.ChargedBundleSemantics.reindex (srcRoute (f := f) SL SR j hrs)).symm
      (AdaptiveDFT.ChargedBundleSemantics.reindex (dstRoute (f := f) DL DR j hrd)
        (original m S.auxDim f w)) =
    original m S.auxDim f ((Equiv.ofBijective _ hRS).symm (routeD DL DR j w)) := by
  rw [Equiv.symm_apply_eq]
  change AdaptiveDFT.ChargedBundleSemantics.wordAt _ _ = AdaptiveDFT.ChargedBundleSemantics.wordAt _ _
  rw [wordAt_dst, wordAt_src]
  congr 1
  exact ((Equiv.ofBijective _ hRS).apply_symm_apply _).symm

end KernelHelpers

/-- The physical kernel of one free rectangle pair. `treeS`/`treeD` are the tree
picks on the aux axes; the endpoint picks are the tree picks plus the bundle
axes `[0, hs)` / `[0, hd)`. -/
theorem kernel (SL SR DL DR : Half S.Sym S.auxDim) (hs hd : ℕ)
    (hspan : ∀ dst : Bool, m + (if dst then hd else hs) ≤ m + S.auxDim)
    (treeS treeD : Fin S.auxDim → Prop) [DecidablePred treeS] [DecidablePred treeD]
    (hpS : ∀ i, SL.pick i ↔ (i.val < hs ∨ treeS i)) (hpS' : ∀ i, SR.pick i ↔ SL.pick i)
    (hpD : ∀ i, DL.pick i ↔ (i.val < hd ∨ treeD i)) (hpD' : ∀ i, DR.pick i ↔ DL.pick i)
    (hdisS : ∀ i, treeS i → hs ≤ i.val) (hdisD : ∀ i, treeD i → hd ≤ i.val)
    (keepS : ∀ (E : Half S.Sym S.auxDim), (E = SL ∨ E = SR) → ∀ x i, treeS i → E.e x i = x i)
    (depS : ∀ (E : Half S.Sym S.auxDim), (E = SL ∨ E = SR) → ∀ x x',
      (∀ i, ¬ treeS i → x i = x' i) → ∀ i, ¬ treeS i → E.e x i = E.e x' i)
    (keepD : ∀ (E : Half S.Sym S.auxDim), (E = DL ∨ E = DR) → ∀ x i, treeD i → E.e x i = x i)
    (depD : ∀ (E : Half S.Sym S.auxDim), (E = DL ∨ E = DR) → ∀ x x',
      (∀ i, ¬ treeD i → x i = x' i) → ∀ i, ¬ treeD i → E.e x i = E.e x' i)
    (j : Fin m) (hrs : Function.Bijective (srcRoutePair SL SR j))
    (hrd : Function.Bijective (dstRoutePair DL DR j))
    (hRS : Function.Bijective (routeS (f := f) SL SR j))
    (Φ : FrameKernel.Frames S.Sym S.Label S.auxDim) (v w : S.Label)
    (hpair : ∀ y x : Addr S m f,
      let rs := Equiv.ofBijective _ hRS
      let rd := routeD (f := f) DL DR j
      ∑ z : Addr S m f,
        (addrEntry DL.pick (chartMap DL DR y) z * sign (routeSign DL DR j z) * sign (auxChirp y)) *
        (addrEntry SL.pick (rs.symm (rd z)) (chartMap SL SR x) *
          sign (routeSign SL SR j (rs.symm (rd z))) * sign (auxChirp x)) =
      (2 : ℂ) ^ ((S.auxDim + 1) * f) * Φ.bundle v w j y x)
    (QS QD : ℕ → Bool)
    (hQS : ∀ k, QS (bitIndex (f := f) k) = pkAt (auxPick (m := m) treeS) k)
    (hQD : ∀ k, QD (bitIndex (f := f) k) = pkAt (auxPick (m := m) treeD) k)
    (y x0 : Addr S m f) :
    let H := m + S.auxDim
    let Es : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := endpointChart SL SR
    let Ed : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := endpointChart DL DR
    let Rs : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := srcRoute SL SR j hrs
    let Rd : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := dstRoute DL DR j hrd
    (∑ y' : Bits (f * (2 * H)), ∑ x : Bits (f * (2 * H)),
      entry QD (original m S.auxDim f y) y' *
      RectangleAction.coeff (m := m) (ell := 0) hs hd (fun dst _ => if dst then Ed else Es)
        (fun dst _ _ => if dst then Rd else Rs) j 0 0 y' x *
      entry QS x (original m S.auxDim f x0)) *
      sign (auxChirp y) * sign (auxChirp x0) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * Φ.bundle v w j y x0 := by
  dsimp only
  simp only [RectangleAction.coeff, AdaptiveDFT.FreeBundleSemantics.targetEntry,
    AdaptiveDFT.FreeBundleSemantics.sourceEntry, signedValue_eq, code_endpoint, wordAt_endpoint',
    ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
  rw [reorg]
  have hp := hpair y x0
  dsimp only at hp
  rw [← hp, Finset.sum_mul, Finset.sum_mul, ← Equiv.sum_comp (original m S.auxDim f)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [zsrc SL SR DL DR j hrs hrd hRS, code_dst, code_src,
    side_dst DL DR treeD hd (hspan true) QD hQD hdisD DL.pick hpD keepD depD,
    side_src SL SR treeS hs (hspan false) QS hQS hdisS SL.pick hpS keepS depS]
  ring

end
end Multiscale.RectangleBits


