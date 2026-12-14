-- Prove2me | Definitions.hex_a8.hex_bb.Def_DSubmissionMultiscalePlanPair2
-- name    : DSubmissionMultiscalePlanPair2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:14:13.68041+00:00
-- url     : https://prove2.me/theorems/a8bb576d-23e9-54a2-88e1-7a0ffefd269c
-- title:
--   D module Submission.Multiscale.PlanPair
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_98.hex_ec.Def_DSubmissionMultiscalePlanFits2
import Definitions.hex_2b.hex_8b.Def_DSubmissionMultiscaleRectKernel2
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
import Definitions.hex_d0.hex_99.Def_DSubmissionMultiscaleRectangleBits2
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport

set_option autoImplicit false
set_option maxHeartbeats 40000000

/-! # The kernel of one plan rectangle pair

For a key `σ`, a red source `v` and a blue destination `w` (both carrying the common
letters off `D`), the plan's charts (`chartOf`/`srcRouteOf`/`dstRouteOf` of
`srcHalvesOf`/`dstHalvesOf`) composed with the tree Walsh picks and the chirps give
`2^N` times the crossed bundle. The proof builds the rectangle `R(v, w)` and
identifies the plan's chosen halves with `R`'s halves through `PlanFits`. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart Multiscale.Transport Multiscale.RectangleBits
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open AdaptiveDFT.BundleFiberSemantics (entry)
noncomputable section

variable {S : Shape} (B : S.Banks) {m f : ℕ}

/-- The general-`ell` coefficient only reads the charts at `b` and `t`. -/
theorem coeff_at {H ell : ℕ} (hs hd : ℕ)
    (E : Bool → RectangleAction.Local ell → AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)))
    (RC : Bool → Fin m → RectangleAction.Local ell → AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)))
    (j : Fin m) (b t : RectangleAction.Local ell) (y x : OAI.PowerSaving.Binary.Bits (f * (2 * H))) :
    RectangleAction.coeff hs hd E RC j b t y x =
      RectangleAction.coeff (ell := 0) hs hd (fun dst _ => if dst then E true t else E false b)
        (fun dst j' _ => if dst then RC true j' t else RC false j' b) j 0 0 y x := by
  simp only [RectangleAction.coeff, Bool.false_eq_true, ↓reduceIte]

theorem rect_card_I (R : S.Rect) : R.I.card = S.L - R.D.card := by
  have : R.I.card = R.Dᶜ.card := by
    apply Finset.card_nbij' (fun s => s.1) (fun p => (⟨p, R.v p⟩ : S.Sym))
    · intro s hs
      simp only [Rect.I, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hs
      simpa using hs.1
    · intro p hp
      simp only [coe_compl, Set.mem_compl_iff, mem_coe] at hp
      simp [Rect.I, hp]
    · rintro ⟨q, l⟩ hs
      simp only [Rect.I, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hs
      obtain ⟨-, rfl⟩ := hs
      rfl
    · intro p _; rfl
  rw [this, card_compl, Fintype.card_fin]

/-- The pivot rectangle of a key through a red source `v` and a blue destination `w`. -/
def keyRect (σ : S.Key) (hσ : Odd σ.D.card) (hU : σ.D ≠ univ)
    (v w : S.Label) (hvc : ∀ p ∉ σ.D, v p = σ.common p) (hwc : ∀ p ∉ σ.D, w p = σ.common p)
    (hvr : ∀ p ∈ σ.D, ¬ S.blueOf B σ ⟨p, v p⟩) (hwb : ∀ p ∈ σ.D, S.blueOf B σ ⟨p, w p⟩) : S.Rect :=
  { D := σ.D, v := v, w := w, pt := S.ptOf σ, blue := S.blueOf B σ, hD := hσ,
    hpt := ptOf_notMem σ hU
    agree := fun p hp => (hwc p hp).trans (hvc p hp).symm
    srcRed := hvr
    dstBlue := hwb }

theorem srcOrder_nodup (σ : S.Key) :
    (S.ptOf σ :: (List.finRange S.L).filter fun p => p ≠ S.psOf σ ∧ p ≠ S.ptOf σ).Nodup := by
  refine List.nodup_cons.2 ⟨?_, (List.nodup_finRange _).filter _⟩
  simp

theorem srcOrder_mem (σ : S.Key) (hps : S.psOf σ ≠ S.ptOf σ) :
    ∀ p, p ∈ (S.ptOf σ :: (List.finRange S.L).filter fun p => p ≠ S.psOf σ ∧ p ≠ S.ptOf σ) ↔
      p ≠ S.psOf σ := by
  intro p
  simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · exact hps.symm
    · exact h
  · intro h
    by_cases hp : p = S.ptOf σ
    · exact Or.inl hp
    · exact Or.inr ⟨h, hp⟩

theorem dstOrder_nodup (σ : S.Key) :
    ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ) ++
      (List.finRange S.L).filter (fun p => p ∈ σ.D)).Nodup := by
  refine List.Nodup.append ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).filter _) ?_
  intro a ha hb
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
  exact ha.1 hb

theorem dstOrder_mem (σ : S.Key) (hpt : S.ptOf σ ∉ σ.D) :
    ∀ p, p ∈ ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ) ++
      (List.finRange S.L).filter (fun p => p ∈ σ.D)) ↔ p ≠ S.ptOf σ := by
  intro p
  simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact h
    · rintro rfl; exact hpt h
  · intro h
    by_cases hp : p ∈ σ.D
    · exact Or.inr hp
    · exact Or.inl ⟨hp, h⟩

theorem dstOrder_hO (σ : S.Key) (R : S.Rect) (hD : R.D = σ.D) (hpt : R.pt = S.ptOf σ)
    (O : S.Order R.pt) (hO : O.pos = S.dstPos σ) :
    ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O.pos k ∉ R.D := by
  intro k hk
  have hpt' : S.ptOf σ ∉ σ.D := hpt ▸ hD ▸ R.hpt
  have h1 := card_I_le R
  have h2 : ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ)).length =
      σ.Dᶜ.card - 1 := by
    rw [length_filter_finRange (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ)]
    have : univ.filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ) = σ.Dᶜ.erase (S.ptOf σ) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_erase, mem_compl]; tauto
    rw [this, card_erase_of_mem (mem_compl.2 hpt')]
  rw [hD] at h1
  have hk' : k.val < ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ)).length := by
    omega
  rw [hO, hD]
  show List.getD (_ ++ _) k.val S.p₀ ∉ σ.D
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_left hk']
  have := List.getElem_mem hk'
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this.2.1

theorem plainOrder_nodup : ((List.finRange S.L).filter fun p => p ≠ S.p₀).Nodup :=
  (List.nodup_finRange _).filter _

theorem plainOrder_mem : ∀ p, p ∈ ((List.finRange S.L).filter fun p => p ≠ S.p₀) ↔ p ≠ S.p₀ := by
  intro p; simp

theorem pivot_final (hL : Odd S.L) (R : S.Rect) (ps : Fin S.L) (hps : ps ≠ R.pt) (O : S.Order ps)
    (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) (O' : S.Order R.pt)
    (hO' : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O'.pos k ∉ R.D) (j : Fin m)
    (QS QD : ℕ → Bool)
    (hQS : ∀ k, QS (bitIndex (f := f) k) = pkAt (auxPick (m := m) (srcTree R.v R.blue)) k)
    (hQD : ∀ k, QD (bitIndex (f := f) k) = pkAt (auxPick (m := m) (dstTree R.w R.blue)) k)
    (y x0 : Addr S m f) (Es Ed : Option (Half S.Sym S.auxDim × Half S.Sym S.auxDim))
    (hEs : Es = some (R.srcHalf hL false ps hps O hO, R.srcHalf hL true ps hps O hO))
    (hEd : Ed = some (R.dstHalf hL false O' hO', R.dstHalf hL true O' hO'))
    (a b : ℕ) (ha : a = 1) (hb : b = R.I.card - 1) :
    (∑ y' : OAI.PowerSaving.Binary.Bits (f * (2 * (m + S.auxDim))),
      ∑ x : OAI.PowerSaving.Binary.Bits (f * (2 * (m + S.auxDim))),
      entry QD (original m S.auxDim f y) y' *
      RectangleAction.coeff (m := m) (ell := 0) a b
        (fun dst _ => if dst then S.chartOf m f Ed else S.chartOf m f Es)
        (fun dst j' _ => if dst then S.dstRouteOf m f Ed j' else S.srcRouteOf m f Es j') j 0 0 y' x *
      entry QS x (original m S.auxDim f x0)) *
      sign (auxChirp y) * sign (auxChirp x0) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle R.v R.w j y x0 := by
  subst hEs hEd ha hb
  simp only [chartOf, srcRouteOf, dstRouteOf]
  obtain ⟨hrs, hrd, hk⟩ := rect_kernel hL R ps hps O hO O' hO' j QS QD hQS hQD y x0
  rw [← hk]
  simp only [RectangleAction.coeff, Bool.false_eq_true, ↓reduceIte]

theorem plain_final (hL : Odd S.L) (R : PlainRect S) (ps : Fin S.L) (O : S.Order ps) (j : Fin m)
    (QS QD : ℕ → Bool)
    (hQS : ∀ k, QS (bitIndex (f := f) k) = pkAt (auxPick (m := m) (srcTree R.v R.blue)) k)
    (hQD : ∀ k, QD (bitIndex (f := f) k) = pkAt (auxPick (m := m) (dstTree R.w R.blue)) k)
    (y x0 : Addr S m f) (Es Ed : Option (Half S.Sym S.auxDim × Half S.Sym S.auxDim))
    (hEs : Es = some (R.srcHalf hL false ps O, R.srcHalf hL true ps O))
    (hEd : Ed = some (R.dstHalf hL false ps O, R.dstHalf hL true ps O))
    (a b : ℕ) (ha : a = 0) (hb : b = 0) :
    (∑ y' : OAI.PowerSaving.Binary.Bits (f * (2 * (m + S.auxDim))),
      ∑ x : OAI.PowerSaving.Binary.Bits (f * (2 * (m + S.auxDim))),
      entry QD (original m S.auxDim f y) y' *
      RectangleAction.coeff (m := m) (ell := 0) a b
        (fun dst _ => if dst then S.chartOf m f Ed else S.chartOf m f Es)
        (fun dst j' _ => if dst then S.dstRouteOf m f Ed j' else S.srcRouteOf m f Es j') j 0 0 y' x *
      entry QS x (original m S.auxDim f x0)) *
      sign (auxChirp y) * sign (auxChirp x0) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle R.v R.w j y x0 := by
  subst hEs hEd ha hb
  simp only [chartOf, srcRouteOf, dstRouteOf]
  obtain ⟨hrs, hrd, hk⟩ := plain_kernel hL R ps O ps O j QS QD hQS hQD y x0
  rw [← hk]
  simp only [RectangleAction.coeff, Bool.false_eq_true, ↓reduceIte]

theorem plan_pair (hL : Odd S.L) (σ : S.Key) (hσ : σ.Valid)
    (hlet : ∀ p ∈ σ.D, (∃ y, S.blueOf B σ ⟨p, y⟩) ∧ (∃ y, ¬ S.blueOf B σ ⟨p, y⟩))
    (v w : S.Label) (hvc : ∀ p ∉ σ.D, v p = σ.common p) (hwc : ∀ p ∉ σ.D, w p = σ.common p)
    (hvr : ∀ p ∈ σ.D, ¬ S.blueOf B σ ⟨p, v p⟩) (hwb : ∀ p ∈ σ.D, S.blueOf B σ ⟨p, w p⟩)
    (j : Fin m) (QS QD : ℕ → Bool)
    (hQS : ∀ k, QS (bitIndex (f := f) k) = pkAt (auxPick (m := m) (srcTree v (S.blueOf B σ))) k)
    (hQD : ∀ k, QD (bitIndex (f := f) k) = pkAt (auxPick (m := m) (dstTree w (S.blueOf B σ))) k)
    (y x0 : Addr S m f) :
    let Es := S.srcHalvesOf B σ v
    let Ed := S.dstHalvesOf B σ w
    let H := m + S.auxDim
    (∑ y' : OAI.PowerSaving.Binary.Bits (f * (2 * H)), ∑ x : OAI.PowerSaving.Binary.Bits (f * (2 * H)),
      entry QD (original m S.auxDim f y) y' *
      RectangleAction.coeff (m := m) (ell := 0) (S.hsOf σ) (S.hdOf σ)
        (fun dst _ => if dst then S.chartOf m f Ed else S.chartOf m f Es)
        (fun dst j' _ => if dst then S.dstRouteOf m f Ed j' else S.srcRouteOf m f Es j') j 0 0 y' x *
      entry QS x (original m S.auxDim f x0)) *
      sign (auxChirp y) * sign (auxChirp x0) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle v w j y x0 := by
  intro Es Ed H
  by_cases hU : σ.D = univ
  · -- plain chart
    have hvr' : ∀ p, ¬ S.blueOf B σ ⟨p, v p⟩ := fun p => hvr p (hU ▸ mem_univ p)
    have hwb' : ∀ p, S.blueOf B σ ⟨p, w p⟩ := fun p => hwb p (hU ▸ mem_univ p)
    let R : PlainRect S :=
      { v := v, w := w, blue := S.blueOf B σ
        differ := fun p h => hvr' p (h ▸ hwb' p)
        srcRed := hvr'
        dstBlue := hwb' }
    let O := orderOfList S.p₀ _ plainOrder_nodup plainOrder_mem
    let x : PlainData S := ⟨hL, R, S.p₀, O⟩
    have hxs : S.PlainSrcFits B σ v x := ⟨rfl, fun _ => Iff.rfl, rfl, rfl⟩
    have hxd : S.PlainDstFits B σ w x := ⟨rfl, fun _ => Iff.rfl, rfl, rfl⟩
    have hEs : Es = some (R.srcHalf hL false S.p₀ O, R.srcHalf hL true S.p₀ O) := by
      have h : ∃ x : PlainData S, S.PlainSrcFits B σ v x := ⟨x, hxs⟩
      show S.srcHalvesOf B σ v = _
      unfold srcHalvesOf
      rw [if_pos hU, dif_pos h]
      have hc := Classical.choose_spec h
      exact congrArg some (PlainData.srcHalves_congr _ x hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    have hEd : Ed = some (R.dstHalf hL false S.p₀ O, R.dstHalf hL true S.p₀ O) := by
      have h : ∃ x : PlainData S, S.PlainDstFits B σ w x := ⟨x, hxd⟩
      show S.dstHalvesOf B σ w = _
      unfold dstHalvesOf
      rw [if_pos hU, dif_pos h]
      have hc := Classical.choose_spec h
      exact congrArg some (PlainData.dstHalves_congr _ x hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    have hs : S.hsOf σ = 0 := if_pos hU
    have hd : S.hdOf σ = 0 := if_pos hU
    exact plain_final hL R S.p₀ O j QS QD hQS hQD y x0 Es Ed hEs hEd _ _ hs hd
  · -- pivot chart
    let R := keyRect B σ hσ.1 hU v w hvc hwc hvr hwb
    have hps := psOf_ne σ hσ.1 hU
    let Os := orderOfList (S.psOf σ) _ (srcOrder_nodup σ) (srcOrder_mem σ hps)
    let Od : S.Order R.pt := orderOfList (S.ptOf σ) _ (dstOrder_nodup σ)
      (dstOrder_mem σ (ptOf_notMem σ hU))
    have hOd := dstOrder_hO σ R rfl rfl Od rfl
    let xs : SrcData S := ⟨hL, R, S.psOf σ, hps, Os, fun _ => rfl⟩
    let xd : DstData S := ⟨hL, R, Od, hOd⟩
    have hxs : S.SrcFits B σ v xs := ⟨rfl, rfl, rfl, fun _ => Iff.rfl, rfl, rfl⟩
    have hxd : S.DstFits B σ w xd := ⟨rfl, rfl, rfl, fun _ => Iff.rfl, hvc, rfl⟩
    have hEs : Es = some (R.srcHalf hL false (S.psOf σ) hps Os (fun _ => rfl),
        R.srcHalf hL true (S.psOf σ) hps Os (fun _ => rfl)) := by
      have h : ∃ x : SrcData S, S.SrcFits B σ v x := ⟨xs, hxs⟩
      show S.srcHalvesOf B σ v = _
      unfold srcHalvesOf
      rw [if_neg hU, dif_pos h]
      have hc := Classical.choose_spec h
      exact congrArg some
        (SrcData.halves_congr _ xs hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2)
    have hEd : Ed = some (R.dstHalf hL false Od hOd, R.dstHalf hL true Od hOd) := by
      have h : ∃ x : DstData S, S.DstFits B σ w x := ⟨xd, hxd⟩
      show S.dstHalvesOf B σ w = _
      unfold dstHalvesOf
      rw [if_neg hU, dif_pos h]
      have hc := Classical.choose_spec h
      refine congrArg some
        (DstData.halves_congr _ xd hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 ?_ hc.2.2.2.2.2)
      intro p hp
      rw [hc.2.1] at hp
      exact (hc.2.2.2.2.1 p hp).trans (hvc p hp).symm
    have hs : S.hsOf σ = 1 := if_neg hU
    have hd : S.hdOf σ = R.I.card - 1 := by
      rw [rect_card_I]; exact if_neg hU
    exact pivot_final hL R (S.psOf σ) hps Os (fun _ => rfl) Od hOd j QS QD hQS hQD y x0
      Es Ed hEs hEd _ _ hs hd

end
end Multiscale.Shape


