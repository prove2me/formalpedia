-- Prove2me | Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core
-- name    : HodgeComputerFPT_GysinBindChart_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:31:34.985963+00:00
-- url     : https://prove2.me/theorems/24da5112-3091-5e16-870a-4b099f75d911
-- title:
--   # Core Definitions -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindChart_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindChart.lean

import Definitions.hex_63.hex_bd.Def_HodgeComputerFPT_GysinClassAPI
import Definitions.hex_7e.hex_35.Def_HodgeComputerFPT_GysinBindAlgAPI
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Kaehler.Basic

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

/-! ## Core Definitions -/

def wt5 : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

private def derR1PolyRaw (P : MvPolynomial (Fin 4) R1) : MvPolynomial (Fin 4) R1 :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (derR1 (P.coeff m))

private lemma derR1PolyRaw_coeff (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ) :
    (derR1PolyRaw P).coeff m = derR1 (P.coeff m) := by
  dsimp only [derR1PolyRaw]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

/-- Coefficientwise `K`-linear derivation `d/dt` on `MvPolynomial (Fin 4) R₁`. -/
def derR1Poly : MvPolynomial (Fin 4) R1 →ₗ[K] MvPolynomial (Fin 4) R1 where
  toFun := derR1PolyRaw
  map_add' P Q := by
    apply MvPolynomial.ext; intro n
    have hadd : ∀ X Y : MvPolynomial (Fin 4) R1, (X + Y).coeff n = X.coeff n + Y.coeff n :=
      fun X Y => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add X Y) n
    rw [derR1PolyRaw_coeff, hadd, map_add, ← derR1PolyRaw_coeff, ← derR1PolyRaw_coeff, hadd]
  map_smul' c P := by
    apply MvPolynomial.ext; intro n
    simp only [RingHom.id_apply]
    rw [derR1PolyRaw_coeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, derR1PolyRaw_coeff]
    exact derR1.toLinearMap.map_smul c (P.coeff n)

def tRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  fromR1 k tParamR1

/-- The 5 ambient weighted coordinates `(x₀/x_k, x₁/x_k, x₂/x_k, x₃/x_k, u/x_k²)` on `rectOpen k`. -/
def z5Rect (k : Fin 4) : Fin 5 → Sec sU1xTK (rectOpen k) :=
  ![coordRect k 0, coordRect k 1, coordRect k 2, coordRect k 3, uRect k]

/-- Euler weight-scaled coordinates `v_s = wt5 s * z_s` on `rectOpen k`. -/
def v5Rect (k : Fin 4) (s : Fin 5) : Sec sU1xTK (rectOpen k) :=
  (wt5 s : Sec sU1xTK (rectOpen k)) * z5Rect k s

def GRect (k : Fin 4) : Fin 5 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 0 FptSymbols.genericH))
  | ⟨1, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 1 FptSymbols.genericH))
  | ⟨2, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 2 FptSymbols.genericH))
  | ⟨3, _⟩ => dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv 3 FptSymbols.genericH))
  | ⟨4, _⟩ => 3 * (uRect k) ^ 2

def ftRect (k : Fin 4) : Fin 6 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩ => dehom k (derR1Poly Q2_R1)
  | ⟨1, _⟩ => dehom k (derR1Poly h_R1)
  | ⟨2, _⟩ => dehom k (derR1Poly Q1_R1)
  | ⟨3, _⟩ => (2 * dehom k Q1_R1 - uRect k) * dehom k (derR1Poly Q1_R1)
  | ⟨4, _⟩ => dehom k (derR1Poly g2_R1)
  | ⟨5, _⟩ => dehom k (derR1Poly (A_R1 - B_R1))

/-- Explicit `z`-derivatives `fzRect k : Fin 6 → Fin 5 → Sec sU1xTK (rectOpen k)` of `fRect k`. -/
def fzRect (k : Fin 4) : Fin 6 → Fin 5 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j Q2_R1)) s
  | ⟨1, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j h_R1)) s
  | ⟨2, _⟩, s => Fin.lastCases 1 (fun j => dehom k (MvPolynomial.pderiv j Q1_R1)) s
  | ⟨3, _⟩, s =>
    Fin.lastCases (2 * uRect k - dehom k Q1_R1)
      (fun j => (2 * dehom k Q1_R1 - uRect k) * dehom k (MvPolynomial.pderiv j Q1_R1)) s
  | ⟨4, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j g2_R1)) s
  | ⟨5, _⟩, s => Fin.lastCases 0 (fun j => dehom k (MvPolynomial.pderiv j (A_R1 - B_R1))) s

def cPoly (k : Fin 4) : Fin 4 → MvPolynomial (Fin 4) K :=
  Classical.choose (genericH_deg65_homog_mem (Finsupp.single k 65) (by fin_cases k <;> simp))

def cRect (k j : Fin 4) : Sec sU1xTK (rectOpen k) :=
  dehom k (MvPolynomial.map (algebraMap K R1) (cPoly k j))

lemma phiFormVal_mem_exteriorPower {A : Type*} [CommRing A] [Algebra K A]
    (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    phiFormVal (K := K) v ω r ∈ ⋀[A]^3 (KaehlerDifferential K A) := by
  dsimp only [phiFormVal, sumTriplesVal]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.sum_mem _ fun s _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ?_
    have hp : ExteriorAlgebra.ι A (ω p) ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
    have hq : ExteriorAlgebra.ι A (ω q) ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
    have hs : ExteriorAlgebra.ι A (ω s) ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
    have hpq : ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) ∈
        ⋀[A]^2 (KaehlerDifferential K A) :=
      SetLike.GradedMul.mul_mem hp hq
    exact SetLike.GradedMul.mul_mem hpq hs
  · exact Submodule.zero_mem _

/-- **The Global Regular Volume 3-Form `Ω_{T_K}` on `rectOpen k`:**
defined directly via the smooth partition of unity `∑ c_j Φ_j` (NO Jacobian localization needed!). -/
def omegaTK3Rect (k : Fin 4) : deRhamModule K (Sec sU1xTK (rectOpen k)) 3 :=
  ∑ j : Fin 4, cRect k j •
    ⟨phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc,
     phiFormVal_mem_exteriorPower _ _ _⟩

structure RectTransData (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) where
  L : (Sec sU1xTK W)ˣ
  coord_eq : ∀ j : Fin 4, secRes sU1xTK hℓ (coordRect ℓ j) = L.1 * secRes sU1xTK hk (coordRect k j)
  u_eq : secRes sU1xTK hℓ (uRect ℓ) = L.1 ^ 2 * secRes sU1xTK hk (uRect k)
  dehom_eq : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
    secRes sU1xTK hℓ (dehom ℓ P) = L.1 ^ d * secRes sU1xTK hk (dehom k P)
  t_eq : secRes sU1xTK hℓ (tRect ℓ) = secRes sU1xTK hk (tRect k)
  z5_eq : ∀ s : Fin 5, secRes sU1xTK hℓ (z5Rect ℓ s) = L.1 ^ wt5 s * secRes sU1xTK hk (z5Rect k s)
  f_eq : ∀ m : Fin 6, secRes sU1xTK hℓ (fRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (fRect k m)
  ft_eq : ∀ m : Fin 6, secRes sU1xTK hℓ (ftRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (ftRect k m)
  G_eq : ∀ s : Fin 5, secRes sU1xTK hℓ (GRect ℓ s) = L.1 ^ (6 - wt5 s) * secRes sU1xTK hk (GRect k s)
  omegaTK_eq : deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ) =
    deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)

/-- Transition unit `L ∈ (Sec sU1xTK W)ˣ` on any overlap `W ≤ rectOpen k ⊓ rectOpen ℓ`. -/
def rectTransUnit (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) : (Sec sU1xTK W)ˣ :=
  let hW_tk : W ≤ prodDataU1xTK.π₂ ⁻¹ᵁ (tkOpen4 k ⊓ tkOpen4 ℓ) := by
    rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage k, ← rectOpen_eq_preimage ℓ]
    exact le_inf hk hℓ
  let pb := secPullback prodDataU1xTK.h₂ hW_tk
  let L0 : Sec sU1xTK W := pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ (tkCoordAlg ℓ k)))
  let Linv0 : Sec sU1xTK W := pb (secRes sTK inf_le_left (tkChartSecEquiv k (tkCoordAlg k ℓ)))
  have hmul1 : L0 * Linv0 = 1 := by
    dsimp only [L0, Linv0]; rw [← map_mul, (tkChart_overlap k ℓ).1, map_one]
  ⟨L0, Linv0, hmul1, mul_comm L0 Linv0 ▸ hmul1⟩

def q5Rect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  3 * (dehom k Q1_R1) ^ 2

/-- The bridging factor `w_u = u - 2 Q₁` on `rectOpen k`. -/
def wuRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  uRect k - 2 * dehom k Q1_R1

def RRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  uRect k * dehom k (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2)

abbrev e24 : Fin 6 × Fin 4 ≃ Fin 24 := finProdFinEquiv
abbrev e16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv

/-- The 24 basic affine opens `open24 (r, k) = basicOpen (cov6Gen (fRect k) (q5Rect k) r) ⊆ rectOpen k`. -/
def open24 (rk : Fin 6 × Fin 4) : U1_x_TK.Opens :=
  U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen rk.2) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1))

lemma open24_le_rectOpen (rk : Fin 6 × Fin 4) : open24 rk ≤ rectOpen rk.2 :=
  U1_x_TK.basicOpen_le _

lemma isAffineOpen_open24 (rk : Fin 6 × Fin 4) : IsAffineOpen (open24 rk) :=
  (isAffineOpen_rectOpen rk.2).basicOpen _

lemma open24_castSucc_eq_open20 (r : Fin 5) (k : Fin 4) :
    open24 (r.castSucc, k) = open20 (r, k) := by
  have hgen : cov6Gen (fRect k) (q5Rect k) r.castSucc = fRect k r.castSucc := by
    fin_cases r <;> rfl
  simp only [open24, open20, hgen]

abbrev cov24 : FinAffineCover U1_x_TK where
  m := 24
  open_ a := open24 (e24.symm a)
  isAffine a := isAffineOpen_open24 (e24.symm a)
  covers := by
    rw [eq_top_iff, ← cov20.covers]
    refine iSup_le fun a => ?_
    let rk := e20.symm a
    refine le_iSup_of_le (e24 (rk.1.castSucc, rk.2)) ?_
    change open20 rk ≤ open24 (e24.symm (e24 (rk.1.castSucc, rk.2)))
    rw [Equiv.symm_apply_apply, open24_castSucc_eq_open20]

/-- The 4 Artinian indices `![0, 1, 5, 4] : Fin 4 → Fin 6` (`Q₂, h, 3 Q₁², g₂`). -/
def artIdx : Fin 4 → Fin 6 := ![0, 1, 5, 4]

def dtMulOmegaTK4 (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (c : Sec sU1xTK W) : deRhamModule K (Sec sU1xTK W) 4 :=
  ⟨ExteriorAlgebra.ι (Sec sU1xTK W)
      (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
    (c • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1), by
    have h1 : ExteriorAlgebra.ι (Sec sU1xTK W)
        (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) ∈
        ⋀[Sec sU1xTK W]^1 (KaehlerDifferential K (Sec sU1xTK W)) := by simp
    have h3 : c • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1 ∈
        ⋀[Sec sU1xTK W]^3 (KaehlerDifferential K (Sec sU1xTK W)) :=
      Submodule.smul_mem _ c (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).2
    exact SetLike.GradedMul.mul_mem h1 h3⟩

def bridge6Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (r0 r1 r2 r3 : Fin 6) : Sec sU1xTK W :=
  let res := secRes sU1xTK hW
  res (ftRect k 1) *
    bridge6 (res ∘ fRect k) (res (q5Rect k)) (res (wuRect k)) r0 r1 r2 r3 *
    res (RRect k)

def bridge6Cocycle : (cechDeRhamBicomplex sU1xTK cov24).totObj 7 :=
  fun p q hpq =>
    if h : p = 4 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e24.symm (α 0)).2
      have hk0 : opensInter cov24.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _)
      exact dtMulOmegaTK4 k0 hk0
        (bridge6Scalar k0 hk0
          (e24.symm (α 0)).1 (e24.symm (α 1)).1 (e24.symm (α 2)).1 (e24.symm (α 3)).1)
    else 0

def ρ20 (a : Fin 20) : Fin 24 :=
  e24 ((e20.symm a).1.castSucc, (e20.symm a).2)

def ρArt (a : Fin 16) : Fin 24 :=
  e24 (artIdx (e16.symm a).1, (e16.symm a).2)

def lambda3Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (r0 r1 r2 r3 : Fin 5) : Sec sU1xTK W :=
  let res := secRes sU1xTK hW
  lambda3 (K := K) (res ∘ fRect k) (res ∘ ftRect k) r0 r1 r2 r3 * res (RRect k)

def mu2Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (r0 r1 r2 : Fin 5) : Sec sU1xTK W :=
  let res := secRes sU1xTK hW
  mu2 (K := K) (res ∘ fRect k) (res ∘ ftRect k) r0 r1 r2 * res (RRect k)

def lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7 :=
  fun p q hpq =>
    if h : p = 4 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e20.symm (α 0)).2
      have hk0 : opensInter cov20.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _)
      exact dtMulOmegaTK4 k0 hk0
        (lambda3Scalar k0 hk0
          (e20.symm (α 0)).1 (e20.symm (α 1)).1 (e20.symm (α 2)).1 (e20.symm (α 3)).1)
    else 0

def mu2Cochain : (cechDeRhamBicomplex sU1xTK cov20).totObj 6 :=
  fun p q hpq =>
    if h : p = 4 ∧ q = 2 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e20.symm (α 0)).2
      have hk0 : opensInter cov20.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _)
      exact dtMulOmegaTK4 k0 hk0
        (mu2Scalar k0 hk0 (e20.symm (α 0)).1 (e20.symm (α 1)).1 (e20.symm (α 2)).1)
    else 0

/-! ## Bundled Theorem Specifications (`Prop` Structures) -/

structure GysinBindChartPart1Bundle : Prop where
  kaehler_D_R1 : ∀ a : R1,
    KaehlerDifferential.D K R1 a = derR1 a • KaehlerDifferential.D K R1 tParamR1
  derR1Poly_coeff : ∀ (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ),
    (derR1Poly P).coeff m = derR1 (P.coeff m)
  derR1Poly_monomial : ∀ (m : Fin 4 →₀ ℕ) (c : R1),
    derR1Poly (MvPolynomial.monomial m c) = MvPolynomial.monomial m (derR1 c)
  derR1Poly_C : ∀ c : R1,
    derR1Poly (MvPolynomial.C c) = MvPolynomial.C (derR1 c)
  derR1Poly_X : ∀ j : Fin 4,
    derR1Poly (MvPolynomial.X j) = 0
  derR1Poly_mul : ∀ P Q : MvPolynomial (Fin 4) R1,
    derR1Poly (P * Q) = P * derR1Poly Q + Q * derR1Poly P
  derR1Poly_pow : ∀ (P : MvPolynomial (Fin 4) R1) (n : ℕ),
    derR1Poly (P ^ n) = (n : MvPolynomial (Fin 4) R1) * P ^ (n - 1) * derR1Poly P
  derR1Poly_isHomogeneous : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) R1},
    P.IsHomogeneous d → (derR1Poly P).IsHomogeneous d
  derR1Poly_map_K : ∀ P : MvPolynomial (Fin 4) K,
    derR1Poly (MvPolynomial.map (algebraMap K R1) P) = 0
  derR1Poly_h_R1 :
    derR1Poly h_R1 = polyCurveH (fun j => derR1 (zVarsR1 j))
  derR1Poly_psiPoly_zVarsR1 :
    derR1Poly (psiPoly zVarsR1) = 0
  z5Rect_castSucc : ∀ (k j : Fin 4), z5Rect k j.castSucc = coordRect k j
  z5Rect_last : ∀ k : Fin 4, z5Rect k 4 = uRect k
  z5Rect_self : ∀ k : Fin 4, z5Rect k k.castSucc = 1
  D_dehom : ∀ (k : Fin 4) (P : MvPolynomial (Fin 4) R1),
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
      dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j P) •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j)
  euler_dehom : ∀ (k : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
    ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) = (d : Sec sU1xTK (rectOpen k)) * dehom k P
  GRect_castSucc : ∀ (k j : Fin 4),
    GRect k j.castSucc =
      dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH))
  GRect_last : ∀ k : Fin 4, GRect k 4 = 3 * (uRect k) ^ 2
  uRect_cube_add_H : ∀ k : Fin 4,
    (uRect k) ^ 3 + dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) = 0
  euler_GRect : ∀ k : Fin 4, ∑ s : Fin 5, v5Rect k s * GRect k s = 0
  sum_GRect_D_z5Rect : ∀ k : Fin 4,
    ∑ s : Fin 5, GRect k s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) = 0
  ftRect_one_eq : ∀ k : Fin 4,
    ftRect k 1 = dehom k (polyCurveH (fun j => derR1 (zVarsR1 j)))
  D_fRect : ∀ (k : Fin 4) (m : Fin 6),
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (fRect k m) =
      ftRect k m • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ s : Fin 5, fzRect k m s •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s)
  euler_fzRect : ∀ (k : Fin 4) (m : Fin 6),
    ∑ s : Fin 5, v5Rect k s * fzRect k m s = (gysinWt m : Sec sU1xTK (rectOpen k)) * fRect k m
  fRect_dt_rel : ∀ k : Fin 4,
    ftRect k 2 * fRect k 3 + fRect k 2 * ftRect k 3 +
    ftRect k 0 * fRect k 4 + fRect k 0 * ftRect k 4 +
    ftRect k 1 * fRect k 5 + fRect k 1 * ftRect k 5 = 0
  fRect_ds_rel : ∀ (k : Fin 4) (s : Fin 5),
    fzRect k 2 s * fRect k 3 + fRect k 2 * fzRect k 3 s +
    fzRect k 0 s * fRect k 4 + fRect k 0 * fzRect k 4 s +
    fzRect k 1 s * fRect k 5 + fRect k 1 * fzRect k 5 s = GRect k s

universe u

structure GysinBindChartOmegaBundle : Prop where
  cPoly_isHomogeneous : ∀ (k j : Fin 4), (cPoly k j).IsHomogeneous 60
  cPoly_sum_eq : ∀ k : Fin 4,
    (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ 65 =
      ∑ j : Fin 4, cPoly k j * MvPolynomial.pderiv j FptSymbols.genericH
  sum_cRect_mul_GRect : ∀ k : Fin 4,
    ∑ j : Fin 4, cRect k j * GRect k j.castSucc = 1
  vol4EVal_rect_eq_zero : ∀ k : Fin 4,
    vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0
  vol4RVal_rect_eq_zero : ∀ (k : Fin 4) (r : Fin 5),
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0
  totDiff_phiFormVal_rect_eq_zero : ∀ (k : Fin 4) (r : Fin 5),
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k))
      (phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r) = 0
  oneForm_mul_phiFormVal_rect_eq_zero : ∀ (k : Fin 4) (u : Fin 5 → Sec sU1xTK (rectOpen k)) (r : Fin 5),
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (z5Rect k s))) *
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0
  omegaTK3Rect_val : ∀ k : Fin 4,
    (omegaTK3Rect k).1 =
      ∑ j : Fin 4, cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc
  GRect_smul_omegaTK3Rect : ∀ (k : Fin 4) (r : Fin 5),
    GRect k r • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r
  three_u_sq_smul_omegaTK3Rect : ∀ k : Fin 4,
    (3 * (uRect k) ^ 2) • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) 4
  totDiff_omegaTK3Rect_eq_zero : ∀ k : Fin 4,
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k)) (omegaTK3Rect k).1 = 0
  deRhamAlgMap_smul : ∀ {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
      (φ : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A),
      deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x
  deRhamAlgMap_phiFormVal : ∀ {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
      (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5),
      deRhamAlgMap φ (phiFormVal (K := K) v ω r) =
        phiFormVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) r
  deRhamAlgMap_vol4EVal : ∀ {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
      (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
      deRhamAlgMap φ (vol4EVal (K := K) v ω) =
        vol4EVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s))
  deRhamAlgMap_vol4RVal : ∀ {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
      (φ : A →ₐ[K] B) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5),
      deRhamAlgMap φ (vol4RVal (K := K) ω r) =
        vol4RVal (K := K) (fun s => kaehlerMap φ (ω s)) r

structure GysinBindChartKaehlerBundle : Prop where
  totDiff_dt_mul_smul_omegaTK3_of_span :
    ∀ (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (f : Sec sU1xTK W),
      (∃ (ft : Sec sU1xTK W) (fz : Fin 5 → Sec sU1xTK W),
        KaehlerDifferential.D K (Sec sU1xTK W) f =
          ft • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
            ∑ s : Fin 5, fz s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s))) →
      deRhamTotalDiff K (Sec sU1xTK W)
        (ExteriorAlgebra.ι (Sec sU1xTK W)
            (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
          (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0
  tkChartRing_mem_adjoin : ∀ (k : Fin 4) (b : TKChartRing k),
    b ∈ Algebra.adjoin K (insert (tkUAlg k) (Set.range (tkCoordAlg k)))
  kaehler_span_rectOpen : ∀ (k : Fin 4) (a : Sec sU1xTK (rectOpen k)),
    ∃ (at_ : Sec sU1xTK (rectOpen k)) (az : Fin 5 → Sec sU1xTK (rectOpen k)),
      KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) a =
        at_ • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
          ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s)
  kaehler_span_of_isLocalization :
    ∀ (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k)),
      (letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra;
        IsLocalization.Away g (Sec sU1xTK W)) →
      ∀ (a : Sec sU1xTK W),
        ∃ (at_ : Sec sU1xTK W) (az : Fin 5 → Sec sU1xTK W),
          KaehlerDifferential.D K (Sec sU1xTK W) a =
            at_ • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
              ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s))
  totDiff_dt_mul_smul_omegaTK3_of_isLocalization :
    ∀ (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k)),
      (letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra;
        IsLocalization.Away g (Sec sU1xTK W)) →
      ∀ (f : Sec sU1xTK W),
        deRhamTotalDiff K (Sec sU1xTK W)
          (ExteriorAlgebra.ι (Sec sU1xTK W)
              (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
            (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0

structure GysinBindChartScaleBundle : Prop where
  phiFormVal_scale :
    ∀ {A : Type u} [CommRing A] [Algebra K A] (L : A) (z : Fin 5 → A) (r : Fin 5),
      phiFormVal (K := K)
        (fun m => (wt5 m : A) * (L ^ wt5 m * z m))
        (fun s => KaehlerDifferential.D K A (L ^ wt5 s * z s)) r =
      L ^ (6 - wt5 r) •
        phiFormVal (K := K)
          (fun m => (wt5 m : A) * z m)
          (fun s => KaehlerDifferential.D K A (z s)) r

structure GysinBindChartTransBundle : Prop where
  coord_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (j : Fin 4),
    secRes sU1xTK hℓ (coordRect ℓ j) = (rectTransUnit k ℓ hk hℓ).1 * secRes sU1xTK hk (coordRect k j)
  u_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ),
    secRes sU1xTK hℓ (uRect ℓ) = (rectTransUnit k ℓ hk hℓ).1 ^ 2 * secRes sU1xTK hk (uRect k)
  dehom_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ)
      {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
    secRes sU1xTK hℓ (dehom ℓ P) = (rectTransUnit k ℓ hk hℓ).1 ^ d * secRes sU1xTK hk (dehom k P)
  t_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ),
    secRes sU1xTK hℓ (tRect ℓ) = secRes sU1xTK hk (tRect k)
  z5_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (s : Fin 5),
    secRes sU1xTK hℓ (z5Rect ℓ s) = (rectTransUnit k ℓ hk hℓ).1 ^ wt5 s * secRes sU1xTK hk (z5Rect k s)
  f_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (m : Fin 6),
    secRes sU1xTK hℓ (fRect ℓ m) = (rectTransUnit k ℓ hk hℓ).1 ^ gysinWt m * secRes sU1xTK hk (fRect k m)
  ft_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (m : Fin 6),
    secRes sU1xTK hℓ (ftRect ℓ m) = (rectTransUnit k ℓ hk hℓ).1 ^ gysinWt m * secRes sU1xTK hk (ftRect k m)
  G_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (s : Fin 5),
    secRes sU1xTK hℓ (GRect ℓ s) = (rectTransUnit k ℓ hk hℓ).1 ^ (6 - wt5 s) * secRes sU1xTK hk (GRect k s)
  omegaTK_eq : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ),
    deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ) =
      deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)

structure GysinBindChartCoversBundle : Prop where
  q5Rect_eq : ∀ k : Fin 4, q5Rect k = fRect k 3 - fRect k 2 * wuRect k
  RRect_trans : ∀ {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
      (T : RectTransData k ℓ hk hℓ),
      secRes sU1xTK hℓ (RRect ℓ) = T.L.1 ^ 6 * secRes sU1xTK hk (RRect k)
  q5Rect_trans : ∀ {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
      (T : RectTransData k ℓ hk hℓ),
      secRes sU1xTK hℓ (q5Rect ℓ) = T.L.1 ^ 4 * secRes sU1xTK hk (q5Rect k)
  wuRect_trans : ∀ {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
      (T : RectTransData k ℓ hk hℓ),
      secRes sU1xTK hℓ (wuRect ℓ) = T.L.1 ^ 2 * secRes sU1xTK hk (wuRect k)
  isUnit_cov6Gen_on_open24 : ∀ rk : Fin 6 × Fin 4,
    IsUnit (secRes sU1xTK (open24_le_rectOpen rk) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1))
  isLocalization_away_basicOpen_inter :
    ∀ {X : Scheme.{0}} {sX : X ⟶ SpecK} {R : X.Opens},
      IsAffineOpen R → ∀ {n : ℕ} (W : Fin (n + 1) → X.Opens),
      (∀ i : Fin (n + 1), ∃ g : Sec sX R, W i ⊓ R = X.basicOpen (secToΓ sX R g)) →
      ∀ (hW0 : W 0 ≤ R),
      ∃ g : Sec sX R,
        letI : Algebra (Sec sX R) (Sec sX (⨅ i : Fin (n + 1), W i)) :=
          (secRes sX (iInf_le W 0 |>.trans hW0)).toRingHom.toAlgebra
        IsLocalization.Away g (Sec sX (⨅ i : Fin (n + 1), W i))
  open24_inf_rectOpen_eq_basicOpen : ∀ (r : Fin 6) (ℓ k : Fin 4),
    ∃ g : Sec sU1xTK (rectOpen k),
      open24 (r, ℓ) ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g)
  one_mem_span_artRect : ∀ k : Fin 4,
    (1 : Sec sU1xTK (rectOpen k)) ∈
      Ideal.span (Set.range fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j))
  cov24_opensInter_isLocalization : ∀ {q : ℕ} (α : Fin (q + 1) → Fin 24),
    let k0 := (e24.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov24.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov24.open_ α))
  isUnit_cov6Gen_on_inter : ∀ {k0 : Fin 4} {rk : Fin 6 × Fin 4} {W : U1_x_TK.Opens},
    (hk0 : W ≤ rectOpen k0) → W ≤ open24 rk →
    IsUnit (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) rk.1))
  dtMulOmegaTK4_res : ∀ (k : Fin 4) {W V : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (hVW : V ≤ W)
      (c : Sec sU1xTK W),
      deRhamSecRes sU1xTK hVW 4 (dtMulOmegaTK4 k hW c) =
        dtMulOmegaTK4 k (hVW.trans hW) (secRes sU1xTK hVW c)
  dtMulOmegaTK4_chart_change : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens}
      (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (c : Sec sU1xTK W),
      dtMulOmegaTK4 ℓ hℓ c = dtMulOmegaTK4 k hk c
  dtMulOmegaTK4_zero : ∀ (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k),
      dtMulOmegaTK4 k hW 0 = 0
  dtMulOmegaTK4_add : ∀ (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (c₁ c₂ : Sec sU1xTK W),
      dtMulOmegaTK4 k hW (c₁ + c₂) = dtMulOmegaTK4 k hW c₁ + dtMulOmegaTK4 k hW c₂
  dtMulOmegaTK4_zsmul : ∀ (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (n : ℤ) (c : Sec sU1xTK W),
      dtMulOmegaTK4 k hW (n • c) = n • dtMulOmegaTK4 k hW c
  dtMulOmegaTK4_sum : ∀ {ι : Type u} (s : Finset ι) (k : Fin 4) {W : U1_x_TK.Opens}
      (hW : W ≤ rectOpen k) (c : ι → Sec sU1xTK W),
      dtMulOmegaTK4 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaTK4 k hW (c i)
  bridge6Scalar_chart_change : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens}
      (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 6),
      bridge6Scalar ℓ hℓ r0 r1 r2 r3 = bridge6Scalar k hk r0 r1 r2 r3
  bridge6Cocycle_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 7)),
      ¬ (p = 4 ∧ q = 3) → (bridge6Cocycle p q hpq : cechObj sU1xTK cov24.open_ p q) = 0
  bridge6Cocycle_apply_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 7)),
      ¬ (p = 4 ∧ q = 3) → ∀ (α : Fin (q + 1) → Fin cov24.m), bridge6Cocycle p q hpq α = 0
  hρ20 : ∀ a : Fin 20, cov20.open_ a ≤ cov24.open_ (ρ20 a)
  lambda3Scalar_chart_change : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens}
      (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 5),
      lambda3Scalar ℓ hℓ r0 r1 r2 r3 = lambda3Scalar k hk r0 r1 r2 r3
  mu2Scalar_chart_change : ∀ (k ℓ : Fin 4) {W : U1_x_TK.Opens}
      (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 : Fin 5),
      mu2Scalar ℓ hℓ r0 r1 r2 = mu2Scalar k hk r0 r1 r2
  lambda3Cocycle_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 7)),
      ¬ (p = 4 ∧ q = 3) → (lambda3Cocycle p q hpq : cechObj sU1xTK cov20.open_ p q) = 0
  lambda3Cocycle_apply_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 7)),
      ¬ (p = 4 ∧ q = 3) → ∀ (α : Fin (q + 1) → Fin cov20.m), lambda3Cocycle p q hpq α = 0
  mu2Cochain_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 6)),
      ¬ (p = 4 ∧ q = 2) → (mu2Cochain p q hpq : cechObj sU1xTK cov20.open_ p q) = 0
  mu2Cochain_apply_eq_zero_of_ne : ∀ {p q : ℕ} (hpq : PLift (p + q = 6)),
      ¬ (p = 4 ∧ q = 2) → ∀ (α : Fin (q + 1) → Fin cov20.m), mu2Cochain p q hpq α = 0
  cov20_opensInter_isLocalization : ∀ {q : ℕ} (α : Fin (q + 1) → Fin 20),
    let k0 := (e20.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov20.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov20.open_ α))

end FptGysinBindChart


