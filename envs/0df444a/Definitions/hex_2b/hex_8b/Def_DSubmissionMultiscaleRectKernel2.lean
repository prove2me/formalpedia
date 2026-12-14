-- Prove2me | Definitions.hex_2b.hex_8b.Def_DSubmissionMultiscaleRectKernel2
-- name    : DSubmissionMultiscaleRectKernel2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:59:23.150116+00:00
-- url     : https://prove2.me/theorems/2b8b3b4f-8ecb-54d3-9752-68e77772cbd7
-- title:
--   D module Submission.Multiscale.RectKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d0.hex_99.Def_DSubmissionMultiscaleRectangleBits2
import Definitions.hex_e8.hex_d7.Def_DSubmissionMultiscaleCompositePlain2
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The physical kernel of a concrete free rectangle pair

`RectangleBits.kernel` instantiated with the four endpoint halves of a `Rect`
(common symbols, pivot chart, bundle widths `1` and `|I| - 1`) and of a
`PlainRect` (no common symbols, widths `0`). The tree picks are the blue out-slot
axes of the source and the red out-slot axes of the destination. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart Multiscale.Transport Multiscale.RectangleBits
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open AdaptiveDFT.BundleFiberSemantics (entry)
noncomputable section

variable {S : Shape} {m f : ℕ}

/-- Source tree axes: blue out-slot axes of `v`. -/
def srcTree (v : S.Label) (blue : S.Sym → Prop) [DecidablePred blue] (i : Fin S.auxDim) : Prop :=
  S.L - 1 ≤ i.val ∧ blue (S.tauOf v (fun _ => S.p₀) i)

/-- Destination tree axes: red out-slot axes of `w`. -/
def dstTree (w : S.Label) (blue : S.Sym → Prop) [DecidablePred blue] (i : Fin S.auxDim) : Prop :=
  S.L - 1 ≤ i.val ∧ ¬ blue (S.tauOf w (fun _ => S.p₀) i)

instance (v : S.Label) (blue : S.Sym → Prop) [DecidablePred blue] : DecidablePred (srcTree v blue) :=
  fun _ => Classical.dec _
instance (w : S.Label) (blue : S.Sym → Prop) [DecidablePred blue] : DecidablePred (dstTree w blue) :=
  fun _ => Classical.dec _

variable (hL : Odd S.L)

/-! ## Per-column bijectivity of the routes -/

theorem route_injective (E : Half S.Sym S.auxDim) (j : Fin m) : Function.Injective (route E j) := by
  intro ζ ζ' h
  obtain ⟨hs, hk⟩ := enc_inj j h
  exact kap_inj E j hs hk

theorem srcRoutePair_bijective (EL ER : Half S.Sym S.auxDim) (j : Fin m) :
    Function.Bijective (srcRoutePair EL ER j) := by
  have hinj : Function.Injective (srcRoutePair EL ER j) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [srcRoutePair, Prod.mk.injEq] at h
    rw [route_injective EL j h.1, route_injective ER j h.2]
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem dstRoutePair_bijective (EL ER : Half S.Sym S.auxDim) (j : Fin m) :
    Function.Bijective (dstRoutePair EL ER j) := by
  have hinj : Function.Injective (dstRoutePair EL ER j) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [dstRoutePair, Prod.mk.injEq] at h
    obtain ⟨hs1, hk1⟩ := enc_inj j h.1
    obtain ⟨hs2, hk2⟩ := enc_inj j h.2
    rw [kap_inj EL j hs1 hk2, kap_inj ER j hs2 hk1]
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Dependence of a chart only on the non-tree coordinates, for a tree inside the out axes. -/
theorem dep_of_out (E : Half S.Sym S.auxDim) (T : Fin S.auxDim → Prop)
    (hT : ∀ i, T i → S.L - 1 ≤ i.val)
    (hout : ∀ x i, S.L - 1 ≤ i.val → E.e x i = x i)
    (hin : ∀ x x' : Space (Fin S.auxDim), (∀ i : Fin S.auxDim, i.val < S.L - 1 → x i = x' i) →
      ∀ i : Fin S.auxDim, i.val < S.L - 1 → E.e x i = E.e x' i)
    (x x' : Space (Fin S.auxDim)) (hx : ∀ i, ¬ T i → x i = x' i) (i : Fin S.auxDim) (hi : ¬ T i) :
    E.e x i = E.e x' i := by
  by_cases h : i.val < S.L - 1
  · exact hin x x' (fun k hk => hx k fun hT' => absurd (hT k hT') (not_le.2 hk)) i h
  · rw [hout x i (not_lt.1 h), hout x' i (not_lt.1 h)]
    exact hx i hi

theorem Rect.two_le' (R : S.Rect) : 2 ≤ S.L := by
  have h1 : 0 < R.D.card := R.hD.pos
  have h2 := card_insert_of_notMem R.hpt
  have h3 := card_le_univ (insert R.pt R.D)
  rw [Fintype.card_fin] at h3; omega

theorem Rect.card_I_le' (R : S.Rect) : R.I.card ≤ S.L := by
  have hsub : R.I ⊆ R.Dᶜ.image (fun p => (⟨p, R.v p⟩ : S.Sym)) := by
    intro s hs
    simp only [Rect.I, mem_filter, mem_univ, true_and] at hs
    obtain ⟨q, l⟩ := s
    simp only at hs
    obtain ⟨hq, rfl⟩ := hs
    exact mem_image.2 ⟨q, mem_compl.2 hq, rfl⟩
  have := (card_le_card hsub).trans card_image_le
  have h2 := card_le_univ R.Dᶜ
  rw [Fintype.card_fin] at h2; omega

theorem rect_kernel (R : S.Rect) (ps : Fin S.L) (hps : ps ≠ R.pt) (O : S.Order ps)
    (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) (O' : S.Order R.pt)
    (hO' : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O'.pos k ∉ R.D) (j : Fin m)
    (QS QD : ℕ → Bool)
    (hQS : ∀ k, QS (bitIndex (f := f) k) = pkAt (auxPick (m := m) (srcTree R.v R.blue)) k)
    (hQD : ∀ k, QD (bitIndex (f := f) k) = pkAt (auxPick (m := m) (dstTree R.w R.blue)) k)
    (y x0 : Addr S m f) :
    let SL := R.srcHalf hL false ps hps O hO
    let SR := R.srcHalf hL true ps hps O hO
    let DL := R.dstHalf hL false O' hO'
    let DR := R.dstHalf hL true O' hO'
    ∃ (hrs : Function.Bijective (srcRoutePair SL SR j)) (hrd : Function.Bijective (dstRoutePair DL DR j)),
    let H := m + S.auxDim
    let Es : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := endpointChart SL SR
    let Ed : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := endpointChart DL DR
    let Rs : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := srcRoute SL SR j hrs
    let Rd : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := dstRoute DL DR j hrd
    (∑ y' : Bits (f * (2 * H)), ∑ x : Bits (f * (2 * H)),
      entry QD (original m S.auxDim f y) y' *
      RectangleAction.coeff (m := m) (ell := 0) 1 (R.I.card - 1) (fun dst _ => if dst then Ed else Es)
        (fun dst _ _ => if dst then Rd else Rs) j 0 0 y' x *
      entry QS x (original m S.auxDim f x0)) *
      sign (auxChirp y) * sign (auxChirp x0) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle R.v R.w j y x0 := by
  intro SL SR DL DR
  refine ⟨srcRoutePair_bijective SL SR j, dstRoutePair_bijective DL DR j, ?_⟩
  have h2 := R.two_le'
  have hIL := R.card_I_le'
  have hax : S.L - 1 ≤ S.auxDim := by have := S.lt_auxDim (S.L - 2) (by omega); omega
  have hTS : ∀ i, srcTree R.v R.blue i → S.L - 1 ≤ i.val := fun _ h => h.1
  have hTD : ∀ i, dstTree R.w R.blue i → S.L - 1 ≤ i.val := fun _ h => h.1
  exact RectangleBits.kernel SL SR DL DR 1 (R.I.card - 1)
    (fun dst => by cases dst <;> simp <;> omega)
    (srcTree R.v R.blue) (dstTree R.w R.blue)
    (fun i => by
      show R.srcPick i ↔ _
      unfold Rect.srcPick srcTree
      constructor
      · rintro (h | ⟨hi, hb⟩)
        · exact .inl (by omega)
        · exact .inr ⟨hi, by rwa [S.tauOf_out' R.v (fun _ => S.p₀) (fun _ => R.pt) i hi]⟩
      · rintro (h | ⟨hi, hb⟩)
        · exact .inl (by omega)
        · exact .inr ⟨hi, by rwa [S.tauOf_out' R.v (fun _ => R.pt) (fun _ => S.p₀) i hi]⟩)
    (fun _ => Iff.rfl)
    (fun i => by
      show R.dstPick i ↔ _
      unfold Rect.dstPick dstTree
      constructor
      · rintro (h | ⟨hi, hb⟩)
        · exact .inl h
        · exact .inr ⟨hi, by rwa [S.tauOf_out' R.w (fun _ => S.p₀) (fun _ => R.pt) i hi]⟩
      · rintro (h | ⟨hi, hb⟩)
        · exact .inl h
        · exact .inr ⟨hi, by rwa [S.tauOf_out' R.w (fun _ => R.pt) (fun _ => S.p₀) i hi]⟩)
    (fun _ => Iff.rfl)
    (fun i h => by have := hTS i h; omega)
    (fun i h => by have := hTD i h; omega)
    (fun E hE x i hi => by
      rcases hE with rfl | rfl
      · exact R.src_e_out hL false ps hps O hO x i (hTS i hi)
      · exact R.src_e_out hL true ps hps O hO x i (hTS i hi))
    (fun E hE x x' hx i hi => by
      rcases hE with rfl | rfl
      · exact dep_of_out _ _ hTS (R.src_e_out hL false ps hps O hO)
          (R.src_e_inside hL false ps hps O hO) x x' hx i hi
      · exact dep_of_out _ _ hTS (R.src_e_out hL true ps hps O hO)
          (R.src_e_inside hL true ps hps O hO) x x' hx i hi)
    (fun E hE x i hi => by
      rcases hE with rfl | rfl
      · exact R.dst_e_out hL false O' hO' x i (hTD i hi)
      · exact R.dst_e_out hL true O' hO' x i (hTD i hi))
    (fun E hE x x' hx i hi => by
      rcases hE with rfl | rfl
      · exact dep_of_out _ _ hTD (R.dst_e_out hL false O' hO')
          (R.dst_e_inside hL false O' hO') x x' hx i hi
      · exact dep_of_out _ _ hTD (R.dst_e_out hL true O' hO')
          (R.dst_e_inside hL true O' hO') x x' hx i hi)
    j _ _ (routeS_bijective (f := f) hL R ps hps O hO j) (S.frames hL S.auxIndex) R.v R.w
    (fun y x => pair hL R ps hps O hO O' hO' j y x) QS QD hQS hQD y x0

theorem plain_kernel (R : PlainRect S) (ps : Fin S.L) (O : S.Order ps) (ps' : Fin S.L) (O' : S.Order ps')
    (j : Fin m) (QS QD : ℕ → Bool)
    (hQS : ∀ k, QS (bitIndex (f := f) k) = pkAt (auxPick (m := m) (srcTree R.v R.blue)) k)
    (hQD : ∀ k, QD (bitIndex (f := f) k) = pkAt (auxPick (m := m) (dstTree R.w R.blue)) k)
    (y x0 : Addr S m f) :
    let SL := R.srcHalf hL false ps O
    let SR := R.srcHalf hL true ps O
    let DL := R.dstHalf hL false ps' O'
    let DR := R.dstHalf hL true ps' O'
    ∃ (hrs : Function.Bijective (srcRoutePair SL SR j)) (hrd : Function.Bijective (dstRoutePair DL DR j)),
    let H := m + S.auxDim
    let Es : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := endpointChart SL SR
    let Ed : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := endpointChart DL DR
    let Rs : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := srcRoute SL SR j hrs
    let Rd : AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * H)) := dstRoute DL DR j hrd
    (∑ y' : Bits (f * (2 * H)), ∑ x : Bits (f * (2 * H)),
      entry QD (original m S.auxDim f y) y' *
      RectangleAction.coeff (m := m) (ell := 0) 0 0 (fun dst _ => if dst then Ed else Es)
        (fun dst _ _ => if dst then Rd else Rs) j 0 0 y' x *
      entry QS x (original m S.auxDim f x0)) *
      sign (auxChirp y) * sign (auxChirp x0) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle R.v R.w j y x0 := by
  intro SL SR DL DR
  refine ⟨srcRoutePair_bijective SL SR j, dstRoutePair_bijective DL DR j, ?_⟩
  have hTS : ∀ i, srcTree R.v R.blue i → S.L - 1 ≤ i.val := fun _ h => h.1
  have hTD : ∀ i, dstTree R.w R.blue i → S.L - 1 ≤ i.val := fun _ h => h.1
  exact RectangleBits.kernel SL SR DL DR 0 0
    (fun dst => by cases dst <;> simp)
    (srcTree R.v R.blue) (dstTree R.w R.blue)
    (fun i => ⟨Or.inr, fun h => h.resolve_left (Nat.not_lt_zero _)⟩)
    (fun _ => Iff.rfl)
    (fun i => ⟨Or.inr, fun h => h.resolve_left (Nat.not_lt_zero _)⟩)
    (fun _ => Iff.rfl)
    (fun i _ => Nat.zero_le _)
    (fun i _ => Nat.zero_le _)
    (fun E hE x i hi => by
      rcases hE with rfl | rfl
      · exact R.src_e_out hL false ps O x i (hTS i hi)
      · exact R.src_e_out hL true ps O x i (hTS i hi))
    (fun E hE x x' hx i hi => by
      rcases hE with rfl | rfl
      · exact dep_of_out _ _ hTS (R.src_e_out hL false ps O)
          (R.src_e_inside hL false ps O) x x' hx i hi
      · exact dep_of_out _ _ hTS (R.src_e_out hL true ps O)
          (R.src_e_inside hL true ps O) x x' hx i hi)
    (fun E hE x i hi => by
      rcases hE with rfl | rfl
      · exact R.dst_e_out hL false ps' O' x i (hTD i hi)
      · exact R.dst_e_out hL true ps' O' x i (hTD i hi))
    (fun E hE x x' hx i hi => by
      rcases hE with rfl | rfl
      · exact dep_of_out _ _ hTD (R.dst_e_out hL false ps' O')
          (R.dst_e_inside hL false ps' O') x x' hx i hi
      · exact dep_of_out _ _ hTD (R.dst_e_out hL true ps' O')
          (R.dst_e_inside hL true ps' O') x x' hx i hi)
    j _ _ (plain_routeS_bijective (f := f) hL R ps O j) (S.frames hL S.auxIndex) R.v R.w
    (fun y x => plain_pair hL R ps O ps' O' j y x) QS QD hQS hQD y x0

end
end Multiscale.Shape


