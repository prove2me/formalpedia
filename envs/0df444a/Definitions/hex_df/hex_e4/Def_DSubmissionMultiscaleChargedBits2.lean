-- Prove2me | Definitions.hex_df.hex_e4.Def_DSubmissionMultiscaleChargedBits2
-- name    : DSubmissionMultiscaleChargedBits2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:00:25.790421+00:00
-- url     : https://prove2.me/theorems/dfe4affd-afd2-507b-aa69-d1e4cbb07293
-- title:
--   D module Submission.Multiscale.ChargedBits
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_75.hex_3b.Def_DSubmissionMultiscaleChargedComposite2
import Definitions.hex_d0.hex_99.Def_DSubmissionMultiscaleRectangleBits2
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The physical charged kernel

The charged source and destination charts of `ChargedComposite`, with the chirp
folded into their signs, as signed column charts. With the active flags of
query `j`, the crossed entry `ChargedBundleSemantics.crossed` at packed
addresses is `2^((a+1)f)` times the crossed bundle. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart Multiscale.Transport
open AdaptiveDFT.PairedWalshProduct (Address left right phase PackedHalf)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
noncomputable section

variable {S : Shape} {m f : ℕ} (hL : Odd S.L)

/-- Column form of the charged source chart. -/
def chargedSrcCol (v : S.Label) (j : Fin m) (p : Pair m S.auxDim) : Pair m S.auxDim :=
  (enc j (Half.spect j p.1) ((S.frames hL S.auxIndex).primal v (Half.act j p.1)),
   enc j (Half.spect j p.2) ((S.frames hL S.auxIndex).dual v (Half.act j p.2)))

/-- Column form of the charged destination chart. -/
def chargedDstCol (w : S.Label) (j : Fin m) (p : Pair m S.auxDim) : Pair m S.auxDim :=
  (enc j (Half.spect j p.1) ((S.frames hL S.auxIndex).dual w (Half.act j p.2)),
   enc j (Half.spect j p.2) ((S.frames hL S.auxIndex).primal w (Half.act j p.1)))

/-- Column chirp: the active phase of one column. -/
def chirpCol (j : Fin m) (p : Pair m S.auxDim) : F :=
  p.1 (.inl j) * p.2 (.inl j) + ∑ i : Fin S.auxDim, p.1 (.inr i) * p.2 (.inr i)

omit hL in
theorem half_ext' (j : Fin m) {ζ ζ' : Half.Phys m S.auxDim} (hs : Half.spect j ζ = Half.spect j ζ')
    (ha : Half.act j ζ = Half.act j ζ') : ζ = ζ' := by
  funext ω
  rcases ω with k | i
  · by_cases hk : k = j
    · subst hk; exact congrFun ha (.inl ())
    · exact congrFun hs ⟨k, hk⟩
  · exact congrFun ha (.inr i)

omit hL in
theorem dot_cancel' {ι : Type} [Fintype ι] [DecidableEq ι] {x x' : Space ι}
    (h : ∀ y, dot x y = dot x' y) : x = x' := by
  funext i
  have := h (Pi.single i 1)
  simpa [dot, Pi.single_apply] using this

theorem primal_inj (v : S.Label) {x x' : Space (Unit ⊕ Fin S.auxDim)}
    (hx : (S.frames hL S.auxIndex).primal v x = (S.frames hL S.auxIndex).primal v x') : x = x' := by
  apply dot_cancel'
  intro y
  rw [← (S.frames hL S.auxIndex).pairing v x y, ← (S.frames hL S.auxIndex).pairing v x' y, hx]

theorem dual_inj (v : S.Label) {x x' : Space (Unit ⊕ Fin S.auxDim)}
    (hx : (S.frames hL S.auxIndex).dual v x = (S.frames hL S.auxIndex).dual v x') : x = x' := by
  apply dot_cancel'
  intro y
  rw [dot_symm x y, dot_symm x' y, ← (S.frames hL S.auxIndex).pairing v y x,
    ← (S.frames hL S.auxIndex).pairing v y x', hx]

theorem chargedSrcCol_bijective (v : S.Label) (j : Fin m) :
    Function.Bijective (chargedSrcCol hL v j) := by
  have hinj : Function.Injective (chargedSrcCol hL v j) := by
    intro p p' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨hs1, hk1⟩ := enc_inj j h1
    obtain ⟨hs2, hk2⟩ := enc_inj j h2
    exact Prod.ext (half_ext' j hs1 (primal_inj hL v hk1)) (half_ext' j hs2 (dual_inj hL v hk2))
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem chargedDstCol_bijective (w : S.Label) (j : Fin m) :
    Function.Bijective (chargedDstCol hL w j) := by
  have hinj : Function.Injective (chargedDstCol hL w j) := by
    intro p p' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨hs1, hk1⟩ := enc_inj j h1
    obtain ⟨hs2, hk2⟩ := enc_inj j h2
    exact Prod.ext (half_ext' j hs1 (primal_inj hL w hk2)) (half_ext' j hs2 (dual_inj hL w hk1))
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

def srcChart (v : S.Label) (j : Fin m) :
    AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * (m + S.auxDim))) :=
  ColumnChart.chart (colMap (Equiv.ofBijective _ (chargedSrcCol_bijective hL v j))) (chirpCol j ∘ colSplit)

def dstChart (w : S.Label) (j : Fin m) :
    AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * (m + S.auxDim))) :=
  ColumnChart.chart (colMap (Equiv.ofBijective _ (chargedDstCol_bijective hL w j))) (chirpCol j ∘ colSplit)

/-- Active flags of query `j` on one packed column. -/
def activeFlags (j : Fin m) : Tape ℕ :=
  Tape.tab (2 * (m + S.auxDim)) fun q =>
    let q' := q % (m + S.auxDim)
    if q' = j.val ∨ m ≤ q' then 1 else 0

theorem colwise_src (v : S.Label) (j : Fin m) (x : Addr S m f) :
    colwise (Equiv.ofBijective _ (chargedSrcCol_bijective hL v j)) x = chargedSrc hL v j x := by
  funext k
  rcases k with ⟨c, ω⟩ | ⟨c, ω⟩ <;> rfl

theorem colwise_dst (w : S.Label) (j : Fin m) (y : Addr S m f) :
    colwise (Equiv.ofBijective _ (chargedDstCol_bijective hL w j)) y = chargedDst hL w j y := by
  funext k
  rcases k with ⟨c, ω⟩ | ⟨c, ω⟩ <;> rfl

omit hL in
theorem signed_val' (x : F) : AdaptiveDFT.FreeRectangleEndpointsRAM.signed x.val 1 = sign x := by
  rcases bit_cases x with rfl | rfl
  · rfl
  · have h1 : (1 : F).val = 1 := rfl
    simp [AdaptiveDFT.FreeRectangleEndpointsRAM.signed, sign, h1]

omit hL in
theorem signOf_chirp (j : Fin m) (x : Addr S m f) :
    ColumnChart.signOf (f := f) (chirpCol j ∘ colSplit) (original m S.auxDim f x) = chirp j x := by
  rw [signOf_original, chirp, phase_sel, auxChirp, ← sum_add_distrib]
  rfl

/-- Picks of the active flags within a half: query slot `j` and every aux slot. -/
def activePk (j : Fin m) (_ : Bool) : Fin m ⊕ Fin S.auxDim → Bool
  | .inl k => decide (k = j)
  | .inr _ => true

omit hL in
theorem active_pick (j : Fin m) (k : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f) :
    AdaptiveDFT.LinearBundleRAM.selected (activeFlags (S := S) j) (bitIndex k) =
      pkAt (activePk (S := S) j) k := by
  have hlen : (activeFlags (S := S) j).len = 2 * (m + S.auxDim) := by
    simp [activeFlags]
  unfold AdaptiveDFT.LinearBundleRAM.selected
  rw [hlen]
  refine periodic_pick (fun i => decide ((activeFlags (S := S) j).look i 0 ≠ 0)) _ ?_ k
  intro b ω
  have hlt := (pos m S.auxDim b ω).isLt
  simp only [activeFlags, OAI.PowerSaving.Tape.look_tab, if_pos hlt, ne_eq]
  cases ω with
  | inl q =>
    have hv : (pos m S.auxDim b (.inl q)).val % (m + S.auxDim) = q.val := by
      simp only [pos]; split <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt (show q.val < m + S.auxDim by omega)]
    simp only [hv, activePk]
    have := q.isLt
    by_cases hq : q = j
    · subst hq; simp
    · have : q.val ≠ j.val := fun h => hq (Fin.ext h)
      simp [hq, this]
  | inr i =>
    have hv : (pos m S.auxDim b (.inr i)).val % (m + S.auxDim) = m + i.val := by
      simp only [pos]; split <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt (show m + i.val < m + S.auxDim by omega)]
    simp only [hv, activePk]
    simp

open Classical in
omit hL in
theorem entryAt_active (j : Fin m) (y x : Addr S m f) :
    entryAt (activePk (S := S) j) y x = activeEntry j y x := by
  have h : ∀ k : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f,
      (pkAt (activePk (S := S) j) k = true) ↔ activeAt j k := by
    rintro (⟨c, ω | ω⟩ | ⟨c, ω | ω⟩) <;> simp [pkAt, activePk, activeAt]
  unfold entryAt activeEntry
  have h' : ∀ k, (pkAt (activePk (S := S) j) k = false) ↔ ¬ activeAt j k := fun k => by
    rw [← h k]; simp
  exact if_congr (forall_congr' fun k => imp_congr_left (h' k))
    (congrArg sign (Finset.sum_congr rfl fun k _ => if_congr (h k) rfl rfl)) rfl

theorem charged_crossed (v w : S.Label) (j : Fin m) (y x : Addr S m f) :
    AdaptiveDFT.ChargedBundleSemantics.crossed (AdaptiveDFT.LinearBundleRAM.selected (activeFlags (S := S) j))
      (srcChart (f := f) hL v j) (dstChart (f := f) hL w j)
      (original m S.auxDim f y) (original m S.auxDim f x) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle v w j y x := by
  unfold AdaptiveDFT.ChargedBundleSemantics.crossed srcChart dstChart
  rw [ColumnChart.code_chart, ColumnChart.code_chart, ColumnChart.wordAt_chart,
    ColumnChart.wordAt_chart, lift_original, lift_original, colwise_src, colwise_dst,
    signOf_chirp, signOf_chirp, signed_val', signed_val',
    entry_original _ _ (active_pick (S := S) j), entryAt_active]
  exact charged_entry hL v w j y x

end
end Multiscale.Shape


