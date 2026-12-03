-- Prove2me | Definitions.hex_04.hex_8b.Def_HodgeComputerFPT_GysinBindCup_Part12
-- name    : HodgeComputerFPT_GysinBindCup_Part12
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:47:23.089704+00:00
-- url     : https://prove2.me/theorems/048bbbba-2c1d-5f49-be32-7a8860d4488e
-- title:
--   HodgeComputer definitions: GysinBindCup Part12
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindCup_Part12` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindCup.lean

import Definitions.hex_0a.hex_09.Def_HodgeComputerFPT_GysinBindChartAPI
import Definitions.hex_9c.hex_3f.Def_HodgeComputerFPT_CechOmegaLiftAPI

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

def π₂TH : U1_x_TK ⟶ THScheme genericH_isHomogeneous :=
  prodDataU1xTK.π₂ ≫ idTK_to_TH

lemma π₂TH_eq_π₂ : (π₂TH : U1_x_TK ⟶ T_K) = prodDataU1xTK.π₂ :=
  Category.comp_id prodDataU1xTK.π₂

lemma π₂TH_comp_sTH : π₂TH ≫ sTH genericH_isHomogeneous = sU1xTK := by
  rw [π₂TH, Category.assoc, idTK_to_TH_comp, prodDataU1xTK.h₂]

def e80 : Fin 5 × Fin 16 ≃ Fin 80 := finProdFinEquiv

/-- The 80-open cover sets `open80 (r, b) := open20 (r, idxK b) ⊓ π₂TH⁻¹(cov16_TK.open_ b)`. -/
def open80 (rb : Fin 5 × Fin 16) : U1_x_TK.Opens :=
  open20 (rb.1, idxK rb.2) ⊓ (π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2)

lemma open80_le_open20 (rb : Fin 5 × Fin 16) :
    open80 rb ≤ open20 (rb.1, idxK rb.2) := inf_le_left

lemma open80_le_preimage_cov16 (rb : Fin 5 × Fin 16) :
    open80 rb ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 := inf_le_right

lemma open80_le_rectOpen (rb : Fin 5 × Fin 16) :
    open80 rb ≤ rectOpen (idxK rb.2) :=
  (open80_le_open20 rb).trans (open20_le_rectOpen (rb.1, idxK rb.2))

def beta80Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
    (r0 r1 r2 : Fin 5) (a : Fin 5) (ua : IsUnit (secRes sU1xTK hk (GRect k a))) : Sec sU1xTK W :=
  let res := secRes sU1xTK hk
  res (RRect k) *
    cGysinA (K := K) (res ∘ fRect k) (res ∘ ftRect k) (fun m s => res (fzRect k m s)) r0 r1 r2 a *
    ua.unit⁻¹.1

universe u v

structure GysinBindCupScaleBundle : Prop where
  cGysinA_scale :
    ∀ {L : Type u} {A : Type v} [Field L] [CommRing A] [Algebra L A]
      (u : Aˣ) (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5),
      cGysinA (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) i j k s =
        (u⁻¹.1) ^ wt5 s * cGysinA (K := L) f ft fz i j k s
  fzRect_trans :
    ∀ {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
      (T : RectTransData k ℓ hk hℓ) (m : Fin 6) (s : Fin 5),
      secRes sU1xTK hℓ (fzRect ℓ m s) =
        T.L.1 ^ (gysinWt m - wt5 s) * secRes sU1xTK hk (fzRect k m s)
  PhiForm_val_eq_phiFormVal :
    ∀ {L : Type u} {A : Type v} [Field L] [CommRing A] [Algebra L A]
      (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i : Fin 5),
      (FptCechOmegaLift.PhiForm z ω i).1 =
        FptGysinBindAlg.phiFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i
  ThetaForm_val_eq_thetaFormVal :
    ∀ {L : Type u} {A : Type v} [Field L] [CommRing A] [Algebra L A]
      (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i j : Fin 5),
      (FptCechOmegaLift.ThetaForm z ω i j).1 =
        FptGysinBindAlg.thetaFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i j

structure GysinBindCupPullbackBundle : Prop where
  tkOpen4_eq_basicOpen_Z : ∀ k : Fin 4,
    (tkOpen4 k : (THScheme genericH_isHomogeneous).Opens) =
      letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc)
  secPullback_zSec :
    ∀ (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
      (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
        U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
          (Z_hom FptSymbols.genericH k.castSucc))
      {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (s : Fin 5),
      secPullback π₂TH_comp_sTH hWU (zSec genericH_isHomogeneous k hU s) =
        secRes sU1xTK hk (z5Rect k s)
  secPullback_GSec :
    ∀ (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
      (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
        U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
          (Z_hom FptSymbols.genericH k.castSucc))
      {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (s : Fin 5),
      secPullback π₂TH_comp_sTH hWU (GSec genericH_isHomogeneous k hU s) =
        secRes sU1xTK hk (GRect k s)
  secPullback_RSec :
    ∀ (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
      (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
        U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
          (Z_hom FptSymbols.genericH k.castSucc))
      {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k),
      secPullback π₂TH_comp_sTH hWU (RSec genericH_isHomogeneous P4_test_isHomogeneous k hU) =
        secRes sU1xTK hk (RRect k)
  secPullback_GInvSec_mul_GRect :
    ∀ (i : Fin 5) (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
      (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
        U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
          (G_hom FptSymbols.genericH i * Z_hom FptSymbols.genericH k.castSucc))
      {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k),
      secPullback π₂TH_comp_sTH hWU (GInvSec genericH_isHomogeneous i k hU) *
          secRes sU1xTK hk (GRect k i) = 1
  deRhamMap_secPullback_PhiForm :
    ∀ (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
      (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
        U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
          (Z_hom FptSymbols.genericH k.castSucc))
      {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i : Fin 5),
      (deRhamMap (secPullback π₂TH_comp_sTH hWU) 3
          (FptCechOmegaLift.PhiForm (zSec genericH_isHomogeneous k hU)
            (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i)).1 =
        phiFormVal (secRes sU1xTK hk ∘ v5Rect k)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i
  deRhamMap_secPullback_ThetaForm :
    ∀ (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
      (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
        U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
          (Z_hom FptSymbols.genericH k.castSucc))
      {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i j : Fin 5),
      (deRhamMap (secPullback π₂TH_comp_sTH hWU) 2
          (FptCechOmegaLift.ThetaForm (zSec genericH_isHomogeneous k hU)
            (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i j)).1 =
        thetaFormVal (secRes sU1xTK hk ∘ v5Rect k)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i j
  open80_eq_basicOpen : ∀ rb : Fin 5 × Fin 16,
    open80 rb = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen (idxK rb.2))
      (fRect (idxK rb.2) rb.1.castSucc * GRect (idxK rb.2) (idxI rb.2)))
  open80_inf_rectOpen_eq_basicOpen : ∀ (rb : Fin 5 × Fin 16) (k0 : Fin 4),
    open80 rb ⊓ rectOpen k0 = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
      (coordRect k0 (idxK rb.2) * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2)))
  cov80_covers : (⨆ a : Fin 80, open80 (e80.symm a)) = ⊤
  isUnit_GRect_on_cov80 : ∀ {k : Fin 4} {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
      {b : Fin 16}, W ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ b →
      IsUnit (secRes sU1xTK hk (GRect k (idxI b)))

end FptGysinBindCup


