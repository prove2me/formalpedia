-- Prove2me | Definitions.hex_9b.hex_14.Def_HodgeComputerFPT_GysinBindP3_Public
-- name    : HodgeComputerFPT_GysinBindP3_Public
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:43:17.246796+00:00
-- url     : https://prove2.me/theorems/9b145f9d-958f-57d6-9c9d-bafd3c74efb9
-- title:
--   HodgeComputer definitions: GysinBindP3 Public
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_Public` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_0a.hex_09.Def_HodgeComputerFPT_GysinBindChartAPI
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma specMap_appLE_top {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
  Scheme.Hom.appLE_eq_app (Spec.map f)

abbrev p3StdCover : FinAffineCover P3_K where
  m := 4
  open_ := p3Open
  isAffine := isAffineOpen_p3Open
  covers := iSup_p3Open_eq_top

abbrev P3ChartRing (k : Fin 4) : Type :=
  HomogeneousLocalization.Away P3Grad (MvPolynomial.X k : MvPolynomial (Fin 4) K)

lemma x_mem_P3Grad' (k : Fin 4) : (MvPolynomial.X k : MvPolynomial (Fin 4) K) ∈ P3Grad 1 :=
  MvPolynomial.isHomogeneous_X K k

/-- `K`-algebra structure on `P3ChartRing k`. -/
def kToP3ChartRing (k : Fin 4) : K →+* P3ChartRing k :=
  (HomogeneousLocalization.fromZeroRingHom P3Grad _).comp p3ZeroEquiv.toRingHom

instance instAlgebraKP3ChartRing (k : Fin 4) : Algebra K (P3ChartRing k) :=
  (kToP3ChartRing k).toAlgebra

private lemma awayι_comp_sP3 (k : Fin 4) :
    Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one ≫ sP3 =
      Spec.map (CommRingCat.ofHom (algebraMap K (P3ChartRing k))) := by
  rw [sP3, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private lemma awayι_preimage_p3Open (k : Fin 4) :
    ⊤ ≤ (Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one) ⁻¹ᵁ p3Open k := by
  let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrange : ιk.opensRange = p3Open k :=
    Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  rw [← hrange]
  exact ιk.preimage_opensRange.ge

/-- Inverse `K`-algebra map `Sec sP3 (p3Open k) →ₐ[K] P3ChartRing k`. -/
def p3ChartSecInv (k : Fin 4) : Sec sP3 (p3Open k) →ₐ[K] P3ChartRing k where
  toRingHom :=
    ((Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one).appLE
        (p3Open k) ⊤ (awayι_preimage_p3Open k) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom).hom
  commutes' c := by
    let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
    have hle := awayι_preimage_p3Open k
    have h1 := KunnethPullbackAux.appLE_appLE_apply ιk sP3 ⊤ (p3Open k) ⊤
      (le_preimage_top sP3 (p3Open k)) hle ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
    have h2 := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_sP3 k) ⊤ ⊤
      (hle.trans (ιk.preimage_mono (le_preimage_top sP3 (p3Open k))))
    change (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom.hom
      ((ιk.appLE (p3Open k) ⊤ hle).hom ((sP3.appLE ⊤ (p3Open k) (le_preimage_top sP3 (p3Open k))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = algebraMap K (P3ChartRing k) c
    rw [h1]
    have h2' := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) h2
    rw [h2', specMap_appLE_top]
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap K (P3ChartRing k)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K (P3ChartRing k)) :=
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (P3ChartRing k)))
    have h4 := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hnat
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = c :=
      congrArg (fun m => m.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
    change ((Spec.map (CommRingCat.ofHom (algebraMap K (P3ChartRing k)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) = algebraMap K (P3ChartRing k) c
    rw [h4]
    exact congrArg (kToP3ChartRing k) hinv

private lemma p3ChartSecInv_bijective (k : Fin 4) : Function.Bijective (p3ChartSecInv k) := by
  let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrange : ιk ''ᵁ ⊤ = p3Open k := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  exact (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).commRingCatIsoToRingEquiv.bijective.comp
    (KunnethPullbackAux.bijective_appLE_of_eq ιk hrange (awayι_preimage_p3Open k))

/-- `K`-algebra isomorphism `P3ChartRing k ≃ₐ[K] Sec sP3 (p3Open k)`. -/
def p3ChartSecEquiv (k : Fin 4) : P3ChartRing k ≃ₐ[K] Sec sP3 (p3Open k) :=
  (AlgEquiv.ofBijective (p3ChartSecInv k) (p3ChartSecInv_bijective k)).symm

/-- Homogeneous ratio `X_j / X_k` in `P3ChartRing k`. -/
def p3CoordAlg (k j : Fin 4) : P3ChartRing k :=
  HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) 1
    (MvPolynomial.X j) (by simpa using x_mem_P3Grad' j)

lemma p3CoordAlg_self (k : Fin 4) : p3CoordAlg k k = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [p3CoordAlg, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]

def ofBaseAwayP3 (k : Fin 4) : P3ChartRing k →+* TKChartRing k :=
  HomogeneousLocalization.map ofBaseGraded (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp only [map_pow]; rfl⟩)

lemma awayι_comp_piTK_P3 (k : Fin 4) :
    Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ piTK =
      Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k)) ≫
        Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one :=
  awayι_comp_piTK k

def omegaP3_P3 (k : Fin 4) : deRhamSec sP3 (p3Open k) 3 :=
  ((-1 : K) ^ k.1) •
    ⟨ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 0)))) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1)))) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2)))), by
      have h0 : ExteriorAlgebra.ι (Sec sP3 (p3Open k))
          (KaehlerDifferential.D K (Sec sP3 (p3Open k)) (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 0)))) ∈
          ⋀[Sec sP3 (p3Open k)]^1 (KaehlerDifferential K (Sec sP3 (p3Open k))) := by simp
      have h1 : ExteriorAlgebra.ι (Sec sP3 (p3Open k))
          (KaehlerDifferential.D K (Sec sP3 (p3Open k)) (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1)))) ∈
          ⋀[Sec sP3 (p3Open k)]^1 (KaehlerDifferential K (Sec sP3 (p3Open k))) := by simp
      have h2 : ExteriorAlgebra.ι (Sec sP3 (p3Open k))
          (KaehlerDifferential.D K (Sec sP3 (p3Open k)) (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2)))) ∈
          ⋀[Sec sP3 (p3Open k)]^1 (KaehlerDifferential K (Sec sP3 (p3Open k))) := by simp
      exact SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem h0 h1) h2⟩

def permDetR (R : Type*) [CommRing R] (α : Fin 4 → Fin 4) : R :=
  Matrix.det (Matrix.of fun r c : Fin 4 => if α r = c then (1 : R) else 0)

structure ArtSysR1 where
  f : Fin 4 → MvPolynomial (Fin 4) R1
  d : Fin 4 → ℕ
  hf : ∀ j, (f j).IsHomogeneous (d j)
  N : ℕ
  hN : 1 ≤ N
  hdN : ∀ j, d j ≤ N
  A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R1)
  hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j)
  hA : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) R1) ^ N = ∑ j : Fin 4, A i j * f j
  hsum_ge : 4 ≤ ∑ j : Fin 4, d j

def gensArtR1 : Fin 4 → MvPolynomial (Fin 4) R1 :=
  fun j => MvPolynomial.map zPolyToR1 (gensArtZPoly j)

/-- Degrees `![2, 3, 4, 4]` of `gensArtR1`. -/
def degsArt4 : Fin 4 → ℕ := ![2, 3, 4, 4]

def testNumR1P3 : MvPolynomial (Fin 4) R1 :=
  (-Q1_R1) * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) *
    polyCurveH (fun j => derR1 (zVarsR1 j))

def bridge6Class : H_dR sU1xTK ⟨cov24⟩ 7 :=
  H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
    ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed)

def r1OneFormSec (c : R1) : deRhamSec (curveU1.ι ≫ sC) ⊤ 1 :=
  ⟨r1SecEquiv c • ExteriorAlgebra.ι (Sec (curveU1.ι ≫ sC) ⊤)
      (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1)),
    Submodule.smul_mem _ _ (by simp)⟩

/-- Total 1-cocycle `c • dt` in bidegree `(1, 0)` on `curveU1Cover1`. -/
def r1OneFormCocycle (c : R1) : (cechDeRhamBicomplex (curveU1.ι ≫ sC) curveU1Cover1).totObj 1 :=
  fun p q _ =>
    if h : p = 1 ∧ q = 0 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      exact deRhamSecRes (curveU1.ι ≫ sC) (opensInter_le curveU1Cover1.open_ α 0) 1 (r1OneFormSec c)
    else 0

def diagExpP3 (N : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => N - 1

lemma diagExpP3_apply (N : ℕ) (j : Fin 4) : diagExpP3 N j = N - 1 := rfl

def stdEulerScalar (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4) : Sec sP3 W :=
  open Classical in
  if hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N) then
    (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
      ∏ r : Fin 4, (hu r).unit⁻¹.1
  else 0

def stdEulerCocycle (N : ℕ) (e : Fin 4 →₀ ℕ) : (cechDeRhamBicomplex sP3 p3StdCover).totObj 6 :=
  fun p q _ =>
    if h : p = 3 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      exact stdEulerScalar N e (α 0) (opensInter_le p3StdCover.open_ α 0) α •
        deRhamSecRes sP3 (opensInter_le p3StdCover.open_ α 0) 3 (omegaP3_P3 (α 0))
    else 0

def applyPullbackP3 {L : Type} [CommRing L] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX) (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) : H_dR sX hX n :=
  H_dR_pullback hf hX hY n x

/-- Field-level `L`-linear map constructor on `H_dR` from a plain additive/homogeneous function. -/
def mkHdRLinMap {L : Type} [Field L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X)) (n : ℤ)
    (f : H_dR sX hX n → L)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : L) (x : H_dR sX hX n), f (c • x) = c * f x) :
    H_dR sX hX n →ₗ[L] L where
  toFun := f
  map_add' := hadd
  map_smul' := hsmul

/-- Public theorem bundle for Parts 1–4b of `FptGysinBindP3` (zero internal geometry leaked!). -/
structure GysinBindP3PublicBundle : Prop where
  omegaTK_comp_sTK_P3 : omegaTK ≫ sTK = sTK
  gensArtR1_homog : ∀ j : Fin 4, (gensArtR1 j).IsHomogeneous (degsArt4 j)
  r1OneFormCocycle_eq_zero_of_ne : ∀ (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1)),
    ¬ (p = 1 ∧ q = 0) → (r1OneFormCocycle c p q hpq : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ p q) = 0
  r1OneFormCocycle_apply_eq_zero_of_ne : ∀ (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1)),
    ¬ (p = 1 ∧ q = 0) → ∀ (α : Fin (q + 1) → Fin curveU1Cover1.m), r1OneFormCocycle c p q hpq α = 0
  r1OneFormCocycle_closed : ∀ c : R1,
    (cechDeRhamBicomplex (curveU1.ι ≫ sC) curveU1Cover1).totD 1 (r1OneFormCocycle c) = 0
  sum_diagExpP3 : ∀ {N : ℕ}, 1 ≤ N → ∑ j : Fin 4, diagExpP3 N j = 4 * N - 4
  isUnit_p3Coord_on_inter : ∀ {k0 ℓ : Fin 4} {W : P3_K.Opens} (hk0 : W ≤ p3Open k0), W ≤ p3Open ℓ →
    IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ)))
  stdEulerCocycle_eq_zero_of_ne : ∀ (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6)),
    ¬ (p = 3 ∧ q = 3) → (stdEulerCocycle N e p q hpq : cechObj sP3 p3StdCover.open_ p q) = 0
  stdEulerCocycle_apply_eq_zero_of_ne : ∀ (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6)),
    ¬ (p = 3 ∧ q = 3) → ∀ (α : Fin (q + 1) → Fin p3StdCover.m), stdEulerCocycle N e p q hpq α = 0
  stdEulerCocycle_closed : ∀ {N : ℕ}, 1 ≤ N → ∀ (e : Fin 4 →₀ ℕ),
    ∑ j : Fin 4, e j = 4 * N - 4 →
    (cechDeRhamBicomplex sP3 p3StdCover).totD 6 (stdEulerCocycle N e) = 0
  stdEulerCocycle_apply_id_eq : ∀ {N : ℕ} (e : Fin 4 →₀ ℕ),
    let hk0 : opensInter p3StdCover.open_ (id : Fin 4 → Fin 4) ≤ p3Open 0 :=
      opensInter_le p3StdCover.open_ id 0
    ∀ (hu : ∀ j : Fin 4, IsUnit (secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ N)),
    stdEulerCocycle N e 3 3 ⟨rfl⟩ (id : Fin 4 → Fin 4) =
      ((∏ j : Fin 4, secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ e j) *
        ∏ j : Fin 4, (hu j).unit⁻¹.1) • deRhamSecRes sP3 hk0 3 (omegaP3_P3 0)

end FptGysinBindP3


