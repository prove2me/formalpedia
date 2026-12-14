-- Prove2me | Definitions.hex_e8.hex_d7.Def_DSubmissionMultiscaleCompositePlain2
-- name    : DSubmissionMultiscaleCompositePlain2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:58:45.580374+00:00
-- url     : https://prove2.me/theorems/e8d7a3eb-a203-54bc-8891-ec1414875f83
-- title:
--   D module Submission.Multiscale.CompositePlain
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_39.hex_0f.Def_DSubmissionMultiscaleComposite2
import Definitions.hex_43.hex_0d.Def_DSubmissionMultiscaleEndpointPlain2
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The free rectangle composite without common symbols

The analogue of `Composite` for `PlainRect`, with the plain chart: the source
transforms the blue symbols and the destination the red ones. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart
open AdaptiveDFT.PairedWalshProduct (Address left right phase PackedHalf Active Spectator selectPaired)
noncomputable section

variable {S : Shape} {m f : ℕ}
variable (hL : Odd S.L) (R : PlainRect S) (ps : Fin S.L) (O : S.Order ps) (ps' : Fin S.L) (O' : S.Order ps')

def PlainRect.chart : RectangleKernel.RChart S.Sym := RectangleKernel.RChart.plain R.blue

theorem plain_routeS_bijective (j : Fin m) :
    Function.Bijective (routeS (f := f) (R.srcHalf hL false ps O) (R.srcHalf hL true ps O) j) :=
  ⟨routeS_injective _ _ j, Finite.injective_iff_surjective.mp (routeS_injective _ _ j)⟩

theorem plain_routeD_bijective (j : Fin m) :
    Function.Bijective (routeD (f := f) (R.dstHalf hL false ps' O') (R.dstHalf hL true ps' O') j) :=
  ⟨routeD_injective _ _ j, Finite.injective_iff_surjective.mp (routeD_injective _ _ j)⟩

/-! ## The four slices of the rectangle -/

theorem plain_srcL_rest (j : Fin m) (z x : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.KS R.chart =>
        kap (R.srcHalf hL false ps O) j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.rest) ↔
    ∀ c s, ¬ (R.srcHalf hL false ps O).inT s →
      (R.srcHalf hL false ps O).rep j (halfAt z c false) s =
        (R.srcHalf hL false ps O).Θ (Half.act j (halfAt x c false)) s :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL false ps O).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).primal R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL false ps O).inT s ↔ R.chart.inH s := R.src_inT hL false ps O
  have := src_rest_iff (C := R.chart) (E := R.srcHalf hL false ps O)
    (M := (S.frames hL S.auxIndex).primal R.v) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt x c false) (W := left (selectPaired j x).1) (column_left j x) hΘ hT
  exact this

theorem plain_srcR_rest (j : Fin m) (z x : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.KS R.chart =>
        kap (R.srcHalf hL true ps O) j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.rest) ↔
    ∀ c s, ¬ (R.srcHalf hL true ps O).inT s →
      (R.srcHalf hL true ps O).rep j (halfAt z c true) s =
        (R.srcHalf hL true ps O).Θ (Half.act j (halfAt x c true)) s :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL true ps O).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).dual R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL true ps O).inT s ↔ R.chart.inH s := R.src_inT hL true ps O
  have := src_rest_iff (C := R.chart) (E := R.srcHalf hL true ps O)
    (M := (S.frames hL S.auxIndex).dual R.v) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt x c true) (W := right (selectPaired j x).1) (column_right j x) hΘ hT
  exact this

theorem plain_srcL_exp (j : Fin m) (z x : Addr S m f) :
    (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.exponent
        (fun k : Fin f × RectangleKernel.HS R.chart =>
          kap (R.srcHalf hL false ps O) j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp (R.srcHalf hL false ps O) j (halfAt z c false) (halfAt x c false) :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL false ps O).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).primal R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL false ps O).inT s ↔ R.chart.inH s := R.src_inT hL false ps O
  have := src_exp (C := R.chart) (E := R.srcHalf hL false ps O)
    (M := (S.frames hL S.auxIndex).primal R.v) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt x c false) (W := left (selectPaired j x).1) (column_left j x) hΘ hT
  exact this

theorem plain_srcR_exp (j : Fin m) (z x : Addr S m f) :
    (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.exponent
        (fun k : Fin f × RectangleKernel.HS R.chart =>
          kap (R.srcHalf hL true ps O) j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp (R.srcHalf hL true ps O) j (halfAt z c true) (halfAt x c true) :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL true ps O).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).dual R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL true ps O).inT s ↔ R.chart.inH s := R.src_inT hL true ps O
  have := src_exp (C := R.chart) (E := R.srcHalf hL true ps O)
    (M := (S.frames hL S.auxIndex).dual R.v) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt x c true) (W := right (selectPaired j x).1) (column_right j x) hΘ hT
  exact this

theorem plain_dstL_rest (j : Fin m) (z y : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.HS R.chart =>
        kap (R.dstHalf hL false ps' O') j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.rest) ↔
    ∀ c s, ¬ (R.dstHalf hL false ps' O').inT s →
      (R.dstHalf hL false ps' O').rep j (halfAt z c false) s =
        (R.dstHalf hL false ps' O').Θ (Half.act j (halfAt y c false)) s :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL false ps' O').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).primal R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL false ps' O').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL false ps' O'
  have := dst_rest_iff (C := R.chart) (E := R.dstHalf hL false ps' O')
    (M := (S.frames hL S.auxIndex).primal R.w) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt y c false) (W := left (selectPaired j y).1) (column_left j y) hΘ hT
  exact this

theorem plain_dstR_rest (j : Fin m) (z y : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.HS R.chart =>
        kap (R.dstHalf hL true ps' O') j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.rest) ↔
    ∀ c s, ¬ (R.dstHalf hL true ps' O').inT s →
      (R.dstHalf hL true ps' O').rep j (halfAt z c true) s =
        (R.dstHalf hL true ps' O').Θ (Half.act j (halfAt y c true)) s :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL true ps' O').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).dual R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL true ps' O').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL true ps' O'
  have := dst_rest_iff (C := R.chart) (E := R.dstHalf hL true ps' O')
    (M := (S.frames hL S.auxIndex).dual R.w) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt y c true) (W := right (selectPaired j y).1) (column_right j y) hΘ hT
  exact this

theorem plain_dstL_exp (j : Fin m) (z y : Addr S m f) :
    (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.exponent
        (fun k : Fin f × RectangleKernel.KS R.chart =>
          kap (R.dstHalf hL false ps' O') j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp (R.dstHalf hL false ps' O') j (halfAt z c false) (halfAt y c false) :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL false ps' O').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).primal R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL false ps' O').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL false ps' O'
  have := dst_exp (C := R.chart) (E := R.dstHalf hL false ps' O')
    (M := (S.frames hL S.auxIndex).primal R.w) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt y c false) (W := left (selectPaired j y).1) (column_left j y) hΘ hT
  exact this

theorem plain_dstR_exp (j : Fin m) (z y : Addr S m f) :
    (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.exponent
        (fun k : Fin f × RectangleKernel.KS R.chart =>
          kap (R.dstHalf hL true ps' O') j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp (R.dstHalf hL true ps' O') j (halfAt z c true) (halfAt y c true) :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL true ps' O').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).dual R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL true ps' O').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL true ps' O'
  have := dst_exp (C := R.chart) (E := R.dstHalf hL true ps' O')
    (M := (S.frames hL S.auxIndex).dual R.w) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt y c true) (W := right (selectPaired j y).1) (column_right j y) hΘ hT
  exact this

/-- The source side: the combined source entry is the chirped source term of the
crossed factorization at the routed common address. -/
theorem plain_src_side (j : Fin m) (z x : Addr S m f) :
    let EL := R.srcHalf hL false ps O
    let ER := R.srcHalf hL true ps O
    let c := routeS EL ER j z
    addrEntry R.srcPick z (chartMap EL ER x) * sign (routeSign EL ER j z) * sign (auxChirp x) =
      sign (phase (selectPaired j x).1) *
        (if commonSp j c = (selectPaired j x).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.src
          (RectangleKernel.srcHalves (S.frames hL S.auxIndex) (R.chart) R.v (selectPaired j x).1)
          (commonK R.chart j c) := by
  intro EL ER c
  have hpL : ∀ i, EL.pick i ↔ R.srcPick i := fun _ => Iff.rfl
  have hpR : ∀ i, ER.pick i ↔ R.srcPick i := fun _ => Iff.rfl
  rw [lhs_eq R.srcPick EL ER hpL hpR j z x, prod_target, phase_sel, sel_snd]
  have hsp : commonSp j c = commonSp j z := commonSp_enc j z _
  have hk : commonK R.chart j c = _ := commonK_routeS R.chart EL ER j z
  rw [hsp, hk]
  unfold AdaptiveDFT.FreeFrameKernel.src
  dsimp only
  have e1 : (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.exponent
      (fun k => kap EL j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp EL j (halfAt z c false) (halfAt x c false) := plain_srcL_exp hL R ps O j z x
  have e2 : (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.exponent
      (fun k => kap ER j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp ER j (halfAt z c true) (halfAt x c true) := plain_srcR_exp hL R ps O j z x
  have r1 : (fun k : Fin f × RectangleKernel.KS R.chart => kap EL j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.rest ↔
      ∀ c s, ¬ EL.inT s → EL.rep j (halfAt z c false) s = EL.Θ (Half.act j (halfAt x c false)) s :=
    plain_srcL_rest hL R ps O j z x
  have r2 : (fun k : Fin f × RectangleKernel.KS R.chart => kap ER j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.rest ↔
      ∀ c s, ¬ ER.inT s → ER.rep j (halfAt z c true) s = ER.Θ (Half.act j (halfAt x c true)) s :=
    plain_srcR_rest hL R ps O j z x
  rw [e1, e2]
  by_cases hall : ∀ c, tcond EL j (halfAt z c false) (halfAt x c false) ∧
      tcond ER j (halfAt z c true) (halfAt x c true)
  · have hs : commonSp j z = commonSp j x :=
      (commonSp_eq_iff j z x).mpr fun c => ⟨(hall c).1.1, (hall c).2.1⟩
    rw [if_pos hall, if_pos hs, if_pos ⟨r1.mpr fun c => (hall c).1.2, r2.mpr fun c => (hall c).2.2⟩]
    simp only [Finset.sum_add_distrib, sign_add]
    ring
  · rw [if_neg hall]
    by_cases hs : commonSp j z = commonSp j x
    · rw [if_pos hs, if_neg]
      · ring
      · rintro ⟨h1, h2⟩
        exact hall fun c => ⟨⟨((commonSp_eq_iff j z x).mp hs c).1, r1.mp h1 c⟩,
          ⟨((commonSp_eq_iff j z x).mp hs c).2, r2.mp h2 c⟩⟩
    · rw [if_neg hs]; ring

/-- The destination side. -/
theorem plain_dst_side (j : Fin m) (y z : Addr S m f) :
    let EL := R.dstHalf hL false ps' O'
    let ER := R.dstHalf hL true ps' O'
    let c := routeD EL ER j z
    addrEntry R.dstPick (chartMap EL ER y) z * sign (routeSign EL ER j z) * sign (auxChirp y) =
      sign (phase (selectPaired j y).1) *
        (if commonSp j c = (selectPaired j y).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.dst
          (RectangleKernel.dstHalves (S.frames hL S.auxIndex) (R.chart) R.w (selectPaired j y).1)
          (commonK R.chart j c) := by
  intro EL ER c
  have hpL : ∀ i, EL.pick i ↔ R.dstPick i := fun _ => Iff.rfl
  have hpR : ∀ i, ER.pick i ↔ R.dstPick i := fun _ => Iff.rfl
  rw [addrEntry_symm, lhs_eq R.dstPick EL ER hpL hpR j z y, prod_target, phase_sel, sel_snd]
  have hsp : commonSp j c = commonSp j z := commonSp_enc j z _
  have hk : commonK R.chart j c = _ := commonK_routeD R.chart EL ER j z
  rw [hsp, hk]
  unfold AdaptiveDFT.FreeFrameKernel.dst
  dsimp only
  have e1 : (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.exponent
      (fun k => kap EL j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp EL j (halfAt z c false) (halfAt y c false) := plain_dstL_exp hL R ps' O' j z y
  have e2 : (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.exponent
      (fun k => kap ER j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp ER j (halfAt z c true) (halfAt y c true) := plain_dstR_exp hL R ps' O' j z y
  have r1 : (fun k : Fin f × RectangleKernel.HS R.chart => kap EL j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.rest ↔
      ∀ c s, ¬ EL.inT s → EL.rep j (halfAt z c false) s = EL.Θ (Half.act j (halfAt y c false)) s :=
    plain_dstL_rest hL R ps' O' j z y
  have r2 : (fun k : Fin f × RectangleKernel.HS R.chart => kap ER j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.rest ↔
      ∀ c s, ¬ ER.inT s → ER.rep j (halfAt z c true) s = ER.Θ (Half.act j (halfAt y c true)) s :=
    plain_dstR_rest hL R ps' O' j z y
  rw [e1, e2]
  by_cases hall : ∀ c, tcond EL j (halfAt z c false) (halfAt y c false) ∧
      tcond ER j (halfAt z c true) (halfAt y c true)
  · have hs : commonSp j z = commonSp j y :=
      (commonSp_eq_iff j z y).mpr fun c => ⟨(hall c).1.1, (hall c).2.1⟩
    rw [if_pos hall, if_pos hs, if_pos ⟨r2.mpr fun c => (hall c).2.2, r1.mpr fun c => (hall c).1.2⟩]
    simp only [Finset.sum_add_distrib, sign_add]
    ring
  · rw [if_neg hall]
    by_cases hs : commonSp j z = commonSp j y
    · rw [if_pos hs, if_neg]
      · ring
      · rintro ⟨h2, h1⟩
        exact hall fun c => ⟨⟨((commonSp_eq_iff j z y).mp hs c).1, r1.mp h1 c⟩,
          ⟨((commonSp_eq_iff j z y).mp hs c).2, r2.mp h2 c⟩⟩
    · rw [if_neg hs]; ring

set_option synthInstance.maxSize 1024 in
/-- The address-level core of a free rectangle. -/
theorem plain_pair (j : Fin m) (y x : Addr S m f) :
    let SL := R.srcHalf hL false ps O
    let SR := R.srcHalf hL true ps O
    let DL := R.dstHalf hL false ps' O'
    let DR := R.dstHalf hL true ps' O'
    let rs := Equiv.ofBijective _ (plain_routeS_bijective (f := f) hL R ps O j)
    let rd := routeD (f := f) DL DR j
    ∑ z : Addr S m f,
      (addrEntry R.dstPick (chartMap DL DR y) z * sign (routeSign DL DR j z) * sign (auxChirp y)) *
      (addrEntry R.srcPick (rs.symm (rd z)) (chartMap SL SR x) *
        sign (routeSign SL SR j (rs.symm (rd z))) * sign (auxChirp x)) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle R.v R.w j y x := by
  intro SL SR DL DR rs rd
  let Φ := S.frames hL S.auxIndex
  let Yh := RectangleKernel.dstHalves Φ R.chart R.w (selectPaired j y).1
  let Xh := RectangleKernel.srcHalves Φ R.chart R.v (selectPaired j x).1
  let sY := sign (phase (selectPaired j y).1)
  let sX := sign (phase (selectPaired j x).1)
  let G : AdaptiveDFT.FreeFrameKernel.Common (Fin f × RectangleKernel.HS R.chart)
      (Fin f × RectangleKernel.KS R.chart) × Address (Spectator j f) → ℂ := fun p =>
    (sY * (if p.2 = (selectPaired j y).2 then 1 else 0) * AdaptiveDFT.FreeFrameKernel.dst Yh p.1) *
      (sX * (if p.2 = (selectPaired j x).2 then 1 else 0) * AdaptiveDFT.FreeFrameKernel.src Xh p.1)
  have hd : ∀ z, addrEntry R.dstPick (chartMap DL DR y) z * sign (routeSign DL DR j z) *
      sign (auxChirp y) = sY * (if commonSp j (rd z) = (selectPaired j y).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.dst Yh (commonK R.chart j (rd z)) :=
    fun z => plain_dst_side hL R ps' O' j y z
  have hs : ∀ z, addrEntry R.srcPick z (chartMap SL SR x) * sign (routeSign SL SR j z) *
      sign (auxChirp x) = sX * (if commonSp j (routeS SL SR j z) = (selectPaired j x).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.src Xh (commonK R.chart j (routeS SL SR j z)) :=
    fun z => plain_src_side hL R ps O j z x
  have hrs : ∀ c, routeS SL SR j (rs.symm c) = c := fun c => rs.apply_symm_apply c
  have h1 : ∀ z, (addrEntry R.dstPick (chartMap DL DR y) z * sign (routeSign DL DR j z) *
      sign (auxChirp y)) * (addrEntry R.srcPick (rs.symm (rd z)) (chartMap SL SR x) *
        sign (routeSign SL SR j (rs.symm (rd z))) * sign (auxChirp x)) =
      G (commonK R.chart j (rd z), commonSp j (rd z)) := by
    intro z
    rw [hd z, hs (rs.symm (rd z)), hrs]
  rw [Finset.sum_congr rfl fun z _ => h1 z]
  rw [show (∑ z, G (commonK R.chart j (rd z), commonSp j (rd z))) =
      ∑ c, G (commonK R.chart j c, commonSp j c) from
    (Equiv.ofBijective rd (plain_routeD_bijective hL R ps' O' j)).sum_comp
      (fun c => G (commonK R.chart j c, commonSp j c))]
  rw [show (∑ c, G (commonK R.chart j c, commonSp j c)) = ∑ p, G p from
    (Equiv.ofBijective _ (common_bijective (f := f) R.chart j)).sum_comp G]
  rw [Fintype.sum_prod_type, RectangleKernel.bundle_factor Φ R.chart]
  have hsp : ∀ k, ∑ sp : Address (Spectator j f), G (k, sp) =
      sY * sX * (if (selectPaired j y).2 = (selectPaired j x).2 then 1 else 0) *
        (AdaptiveDFT.FreeFrameKernel.dst Yh k * AdaptiveDFT.FreeFrameKernel.src Xh k) := by
    intro k
    rw [Finset.sum_eq_single (selectPaired j y).2]
    · simp only [G, if_true, mul_one]
      ring
    · intro b _ hb
      simp only [G, if_neg hb]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun k _ => hsp k, ← Finset.mul_sum]
  have h2 : (2 : ℂ) ^ ((S.auxDim + 1) * f) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  simp only [sY, sX, Yh, Xh]
  ring

end
end Multiscale.Shape


