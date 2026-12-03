-- Prove2me | Definitions.hex_14.hex_db.Def_HodgeComputerFPT_GysinBindCup_Cov80
-- name    : HodgeComputerFPT_GysinBindCup_Cov80
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:52:13.61258+00:00
-- url     : https://prove2.me/theorems/14db815d-fa11-5450-baa7-004633e95dc9
-- title:
--   HodgeComputer definitions: GysinBindCup Cov80
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindCup_Cov80` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindCup.lean

import Definitions.hex_04.hex_8b.Def_HodgeComputerFPT_GysinBindCup_Part12
import Theorems.hex_ab.hex_5d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_pullback

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

lemma isUnit_six_cup : IsUnit (6 : K) :=
  IsUnit.mk0 (6 : K) (by norm_num)

lemma isUnit_GRect_on_cov80 {k : Fin 4} {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
    {b : Fin 16} (hb : W ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ b) :
    IsUnit (secRes sU1xTK hk (GRect k (idxI b))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.isUnit_GRect_on_cov80 hk hb

abbrev cov80 : FinAffineCover U1_x_TK where
  m := 80
  open_ a := open80 (e80.symm a)
  isAffine a := by
    rw [HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.open80_eq_basicOpen]
    exact (isAffineOpen_rectOpen (idxK (e80.symm a).2)).basicOpen _
  covers := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.cov80_covers

def ρ80_20 (a : Fin 80) : Fin 20 :=
  e20 ((e80.symm a).1, idxK (e80.symm a).2)

lemma hρ80_20 (a : Fin 80) : cov80.open_ a ≤ cov20.open_ (ρ80_20 a) := by
  dsimp only [cov80, cov20, ρ80_20]
  rw [Equiv.symm_apply_apply]
  exact open80_le_open20 (e80.symm a)

/-- Refinement index map `ρ80_16 : cov80 → cov16_TK`. -/
def ρ80_16 (a : Fin 80) : Fin 16 := (e80.symm a).2

lemma hρ80_16 (a : Fin 80) : cov80.open_ a ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ (ρ80_16 a) :=
  open80_le_preimage_cov16 (e80.symm a)

def gysin80 : (cechDeRhamBicomplex sU1xTK cov80).totObj 4 :=
  (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4) gysinDataU1xTK.cocycle

/-- The pulled-back Carlson–Griffiths 3-cocycle on `cov80`. -/
def omega80 : (cechDeRhamBicomplex sU1xTK cov80).totObj 3 :=
  (pullbackChainMap π₂TH_comp_sTH cov80 cov16_TK ρ80_16 hρ80_16).f (Int.ofNat 3)
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)

def beta80 : (cechDeRhamBicomplex sU1xTK cov80).totObj 6 :=
  fun p q _ =>
    if h : p = 4 ∧ q = 2 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := idxK (e80.symm (α 0)).2
      have hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
      let ua2 := isUnit_GRect_on_cov80 hk0
        ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
      exact dtMulOmegaTK4 k0 hk0
        (beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
          (idxI (e80.symm (α 2)).2) ua2)
    else 0

structure GysinBindCupCov80GysinBundle : Prop where
  cov80_opensInter_isLocalization : ∀ {q : ℕ} (α : Fin (q + 1) → Fin 80),
    let k0 := idxK (e80.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov80.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov80.open_ α))
  gysin80_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 4)),
    ¬ (p = 2 ∧ q = 2) → ¬ (p = 3 ∧ q = 1) → ∀ (α : Fin (q + 1) → Fin 80), gysin80 p q hpq α = 0
  omega80_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 3)),
    ¬ (p = 3 ∧ q = 0) → ¬ (p = 2 ∧ q = 1) → ∀ (α : Fin (q + 1) → Fin 80), omega80 p q hpq α = 0
  gysin80_22_eq : ∀ α : Fin 3 → Fin 80,
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 2 2 ⟨rfl⟩ α =
      gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
  gysin80_31_eq : ∀ α : Fin 2 → Fin 80,
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 3 1 ⟨rfl⟩ α =
      gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1

structure GysinBindCupCov80Omega21Bundle : Prop where
  omega80_21_res_val : ∀ {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 2 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β),
    let a0 := idxI (e80.symm (β 0)).2
    let a1 := idxI (e80.symm (β 1)).2
    let u0 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 0).trans (open80_le_preimage_cov16 _)))
    let u1 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 1).trans (open80_le_preimage_cov16 _)))
    (deRhamSecRes sU1xTK hWβ 2 (omega80 2 1 ⟨rfl⟩ β)).1 =
      (-(secRes sU1xTK hk0 (RRect k0) * u0.unit⁻¹.1 * u1.unit⁻¹.1)) •
        thetaFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s))) a0 a1

structure GysinBindCupCov80Omega30Bundle : Prop where
  omega80_30_res_val : ∀ {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 1 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β),
    ∃ c : Sec sU1xTK W,
      (deRhamSecRes sU1xTK hWβ 3 (omega80 3 0 ⟨rfl⟩ β)).1 =
        c • phiFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)))
          (idxI (e80.symm (β 0)).2)

structure GysinBindCupBeta80Bundle : Prop where
  beta80Scalar_res :
    ∀ (k : Fin 4) {W V : U1_x_TK.Opens} (hVW : V ≤ W) (hk : W ≤ rectOpen k)
      (r0 r1 r2 a : Fin 5),
      IsUnit ((secRes sU1xTK hk ∘ fRect k) r0.castSucc) →
      IsUnit ((secRes sU1xTK hk ∘ fRect k) r1.castSucc) →
      IsUnit ((secRes sU1xTK hk ∘ fRect k) r2.castSucc) →
      ∀ (uW : IsUnit (secRes sU1xTK hk (GRect k a)))
      (uV : IsUnit (secRes sU1xTK (hVW.trans hk) (GRect k a))),
      secRes sU1xTK hVW (beta80Scalar k hk r0 r1 r2 a uW) =
        beta80Scalar k (hVW.trans hk) r0 r1 r2 a uV
  beta80Scalar_chart_change :
    ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ)
      (r0 r1 r2 a : Fin 5)
      (uk : IsUnit (secRes sU1xTK hk (GRect k a)))
      (uℓ : IsUnit (secRes sU1xTK hℓ (GRect ℓ a))),
      beta80Scalar ℓ hℓ r0 r1 r2 a uℓ = beta80Scalar k hk r0 r1 r2 a uk
  beta80_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 6)),
    ¬ (p = 4 ∧ q = 2) → (beta80 p q hpq : cechObj sU1xTK cov80.open_ p q) = 0
  beta80_apply_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 6)),
    ¬ (p = 4 ∧ q = 2) → ∀ (α : Fin (q + 1) → Fin 80), beta80 p q hpq α = 0
  cechCup80_gysin_omega_43 : ∀ α : Fin 4 → Fin 80,
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    let ua2 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
    let ua3 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 3).trans (open80_le_preimage_cov16 _))
    cechCup sU1xTK cov80 4 3 gysin80 omega80 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0
        (beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 2)).2) ua2 -
         beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 3)).2) ua3)
  cechCup80_gysin_omega_52 : ∀ α : Fin 3 → Fin 80,
    cechCup sU1xTK cov80 4 3 gysin80 omega80 5 2 ⟨rfl⟩ α = 0
  cechCup80_gysin_omega_61 : ∀ α : Fin 2 → Fin 80,
    cechCup sU1xTK cov80 4 3 gysin80 omega80 6 1 ⟨rfl⟩ α = 0
  cechCup80_gysin_omega_other : ∀ {p q : ℕ} (hpq : PLift (p + q = 4 + 3)),
    ¬ (p = 4 ∧ q = 3) → ¬ (p = 5 ∧ q = 2) → ¬ (p = 6 ∧ q = 1) →
    ∀ α : Fin (q + 1) → Fin 80, cechCup sU1xTK cov80 4 3 gysin80 omega80 p q hpq α = 0

structure GysinBindCupIdBundle : Prop where
  cechCup_gysin80_omega80_add_totD_beta80 :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80 =
      (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle

structure GysinBindCupMainPreBundle : Prop where
  gysin80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 4 gysin80 = 0
  gysinClassM'_eq_gysin80 :
    H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM' =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 4
        ((cechDeRhamComplex sU1xTK cov80).mkH 4 gysin80 gysin80_closed)
  omega80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 3 omega80 = 0
  pullback_omegaR_eq_omega80 :
    H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 3
        ((cechDeRhamComplex sU1xTK cov80).mkH 3 omega80 omega80_closed)

end FptGysinBindCup


