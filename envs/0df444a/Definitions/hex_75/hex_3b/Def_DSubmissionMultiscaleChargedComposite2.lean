-- Prove2me | Definitions.hex_75.hex_3b.Def_DSubmissionMultiscaleChargedComposite2
-- name    : DSubmissionMultiscaleChargedComposite2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:59:43.497284+00:00
-- url     : https://prove2.me/theorems/753ba425-8069-5a4b-8e49-d2b1a50a984d
-- title:
--   D module Submission.Multiscale.ChargedComposite
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_39.hex_0f.Def_DSubmissionMultiscaleComposite2
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The charged rectangle composite at the address level

A charged rectangle sums the chirped framed images of all its sources, Walsh
transforms every active coordinate (query slot `j` and all aux slots of both
halves), and reads each destination at its swapped framed image. Per source
and destination label this is the crossed bundle with no chart: the plain dual
pair of the frames suffices, because the charged mask is constant on the
whole rectangle. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart
open AdaptiveDFT.PairedWalshProduct (Address left right phase PackedHalf Active Spectator selectPaired)
noncomputable section

variable {S : Shape} {m f : ℕ} (hL : Odd S.L)

/-- The source chart of a charged rectangle at query `j`: the primal image on the
left half and the dual image on the right half, spectators in place. -/
def chargedSrc (v : S.Label) (j : Fin m) (x : Addr S m f) : Addr S m f :=
  ofHalves fun c h => enc j (Half.spect j (halfAt x c h))
    ((if h then (S.frames hL S.auxIndex).dual v else (S.frames hL S.auxIndex).primal v)
      (Half.act j (halfAt x c h)))

/-- The destination chart: framed images with the halves swapped, spectators in place. -/
def chargedDst (w : S.Label) (j : Fin m) (y : Addr S m f) : Addr S m f :=
  ofHalves fun c h => enc j (Half.spect j (halfAt y c h))
    ((if h then (S.frames hL S.auxIndex).primal w else (S.frames hL S.auxIndex).dual w)
      (Half.act j (halfAt y c (!h))))

/-- The chirp sign of both charts. -/
def chirp (j : Fin m) (x : Addr S m f) : F := phase (selectPaired j x).1

/-- Active coordinates: the query slot `j` and every aux slot. -/
def activeAt (j : Fin m) : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f → Prop
  | .inl (_, .inl k) => k = j
  | .inr (_, .inl k) => k = j
  | _ => True

open Classical in
def activeEntry (j : Fin m) (y x : Addr S m f) : ℂ :=
  if ∀ k, ¬ activeAt j k → x k = y k then
    sign (∑ k, if activeAt j k then y k * x k else 0) else 0

omit hL in
/-- A half word is determined by its spectators and its active column. -/
theorem half_ext (j : Fin m) {ζ ζ' : Half.Phys m S.auxDim} (hs : Half.spect j ζ = Half.spect j ζ')
    (ha : Half.act j ζ = Half.act j ζ') : ζ = ζ' := by
  funext ω
  rcases ω with k | i
  · by_cases hk : k = j
    · subst hk; exact congrFun ha (.inl ())
    · exact congrFun hs ⟨k, hk⟩
  · exact congrFun ha (.inr i)

omit hL in
theorem dot_cancel {ι : Type} [Fintype ι] [DecidableEq ι] {x x' : Space ι}
    (h : ∀ y, dot x y = dot x' y) : x = x' := by
  funext i
  have := h (Pi.single i 1)
  simpa [dot, Pi.single_apply] using this

theorem frame_inj (v : S.Label) (b : Bool) :
    ∀ x x', (if b then (S.frames hL S.auxIndex).dual v else (S.frames hL S.auxIndex).primal v) x =
      (if b then (S.frames hL S.auxIndex).dual v else (S.frames hL S.auxIndex).primal v) x' → x = x' := by
  intro x x' hx
  apply dot_cancel
  intro y
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    rw [← (S.frames hL S.auxIndex).pairing v x y, ← (S.frames hL S.auxIndex).pairing v x' y, hx]
  · simp only [↓reduceIte] at hx
    rw [dot_symm x y, dot_symm x' y, ← (S.frames hL S.auxIndex).pairing v y x,
      ← (S.frames hL S.auxIndex).pairing v y x', hx]

theorem chargedSrc_bijective (v : S.Label) (j : Fin m) :
    Function.Bijective (chargedSrc (f := f) hL v j) := by
  have hinj : Function.Injective (chargedSrc (f := f) hL v j) := by
    intro z z' h
    apply addr_ext
    intro c b
    have h1 := congrArg (fun x => halfAt x c b) h
    simp only [chargedSrc, halfAt_ofHalves] at h1
    obtain ⟨hs, hk⟩ := enc_inj j h1
    exact half_ext j hs (frame_inj hL v b _ _ hk)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem chargedDst_bijective (w : S.Label) (j : Fin m) :
    Function.Bijective (chargedDst (f := f) hL w j) := by
  have hinj : Function.Injective (chargedDst (f := f) hL w j) := by
    intro z z' h
    apply addr_ext
    intro c b
    have h1 := congrArg (fun x => halfAt x c b) h
    have h2 := congrArg (fun x => halfAt x c (!b)) h
    simp only [chargedDst, halfAt_ofHalves, Bool.not_not] at h1 h2
    refine half_ext j (enc_inj j h1).1 ?_
    have hk := (enc_inj j h2).2
    cases b
    · exact frame_inj hL w false _ _ (by simpa using hk)
    · exact frame_inj hL w true _ _ (by simpa using hk)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

omit hL in
theorem active_cond_iff (j : Fin m) (z w : Addr S m f) :
    (∀ k, ¬ activeAt j k → z k = w k) ↔ commonSp j z = commonSp j w := by
  constructor
  · intro h
    funext k
    rcases k with ⟨c, k⟩ | ⟨c, k⟩
    · exact h (.inl (c, .inl k.1)) k.2
    · exact h (.inr (c, .inl k.1)) k.2
  · intro h k hk
    rcases k with ⟨c, k | i⟩ | ⟨c, k | i⟩
    · exact congrFun h (.inl (c, ⟨k, hk⟩))
    · exact absurd trivial hk
    · exact congrFun h (.inr (c, ⟨k, hk⟩))
    · exact absurd trivial hk

omit hL in
theorem dot_dec (j : Fin m) (ζ η : Half.Phys m S.auxDim) :
    dot (dec j ζ) (dec j η) = ζ (.inl j) * η (.inl j) + ∑ i, ζ (.inr i) * η (.inr i) := by
  unfold dot
  rw [← Equiv.sum_comp (symEnc (S := S)).symm, Fintype.sum_sum_type]
  simp [dec]

open Classical in
omit hL in
theorem active_sum (j : Fin m) (z w : Addr S m f) :
    (∑ k, if activeAt j k then z k * w k else 0) =
      ∑ c, (dot (dec j (halfAt z c false)) (dec j (halfAt w c false)) +
        dot (dec j (halfAt z c true)) (dec j (halfAt w c true))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [dot_dec, dot_dec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Fintype.sum_eq_single j (fun k hk => if_neg (show ¬ activeAt j (.inl (c, .inl k)) from hk)),
    Fintype.sum_eq_single j (fun k hk => if_neg (show ¬ activeAt j (.inr (c, .inl k)) from hk)),
    if_pos (show activeAt j (.inl (c, .inl j)) from rfl), if_pos (show activeAt j (.inr (c, .inl j)) from rfl),
    sum_congr rfl (fun i _ => if_pos (show activeAt j (.inl (c, .inr i)) from trivial)),
    sum_congr rfl (fun i _ => if_pos (show activeAt j (.inr (c, .inr i)) from trivial))]
  rfl

omit hL in
theorem swap_dot {ι : Type} [Fintype ι] (y x : Address ι) :
    dot (AdaptiveDFT.PairedWalshProduct.swap y) x = dot (right y) (left x) + dot (left y) (right x) := by
  unfold dot; exact Fintype.sum_sum_type ..

open Classical in
/-- The charged crossed entry is the crossed bundle. -/
theorem charged_entry (v w : S.Label) (j : Fin m) (y x : Addr S m f) :
    sign (chirp j y) * activeEntry j (chargedDst hL w j y) (chargedSrc hL v j x) * sign (chirp j x) =
      (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle v w j y x := by
  set Φ := S.frames hL S.auxIndex
  have hcond : (∀ k, ¬ activeAt j k → chargedSrc hL v j x k = chargedDst hL w j y k) ↔
      (selectPaired j y).2 = (selectPaired j x).2 := by
    rw [active_cond_iff, chargedSrc, chargedDst, commonSp_enc, commonSp_enc, sel_snd, sel_snd, eq_comm]
  have hsum : (∑ k, if activeAt j k then chargedDst hL w j y k * chargedSrc hL v j x k else 0) =
      dot (AdaptiveDFT.PairedWalshProduct.swap (Φ.frame w (selectPaired j y).1))
        (Φ.frame v (selectPaired j x).1) := by
    rw [active_sum, swap_dot]
    simp only [chargedSrc, chargedDst, halfAt_ofHalves, dec_enc, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    change _ = dot (FrameKernel.Frames.halfImage (Φ.dual w) (right (selectPaired j y).1))
        (FrameKernel.Frames.halfImage (Φ.primal v) (left (selectPaired j x).1)) +
      dot (FrameKernel.Frames.halfImage (Φ.primal w) (left (selectPaired j y).1))
        (FrameKernel.Frames.halfImage (Φ.dual v) (right (selectPaired j x).1))
    rw [FrameKernel.Frames.columns_dot, FrameKernel.Frames.columns_dot, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    change _ = dot (Φ.dual w (FrameKernel.Frames.column (right (selectPaired j y).1) c))
        (Φ.primal v (FrameKernel.Frames.column (left (selectPaired j x).1) c)) +
      dot (Φ.primal w (FrameKernel.Frames.column (left (selectPaired j y).1) c))
        (Φ.dual v (FrameKernel.Frames.column (right (selectPaired j x).1) c))
    rw [column_left, column_left, column_right, column_right]
  have h2 : (2 : ℂ) ^ ((S.auxDim + 1) * f) ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold activeEntry FrameKernel.Frames.bundle chirp
  dsimp only
  by_cases hc : (selectPaired j y).2 = (selectPaired j x).2
  · rw [if_pos (hcond.mpr hc), if_pos hc, hsum, wal_apply]
    field_simp
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
    simp

end
end Multiscale.Shape


