-- Prove2me | Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
-- name    : Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:36:53.014375+00:00
-- url     : https://prove2.me/theorems/9f5de977-540d-4cef-8176-85c791d67b17
-- title:
--   Germ Comp1 Zero Point Left
-- statement:
--   Definitions and structural lemmas for Germ Comp1 Zero Point Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/GermComp1ZeroPointLeft.lean

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_CoeffSyGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
def lin (φ : Pt R 1 d) (m : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => coeff (Finsupp.single ((0 : Fin 1), j) m) (φ i)
def bil (f : PS R 2 d) (m n : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => coeff (Finsupp.single ((0 : Fin 2), i) m + Finsupp.single ((1 : Fin 2), j) n) f
def AxOne (f : PS R 2 d) : Prop := ev (n := 1) ![0, pt R d 0] f = 1 ∧ ev (n := 1) ![pt R d 0, 0] f = 1
def ptPow (R : Type) [CommRing R] {n : ℕ} (d p : ℕ) (j : Fin n) : Pt R n d := fun i => X (j, i) ^ p
def rho (B : FB R d O) (a : O) : Matrix (Fin d) (Fin d) R := lin (B.A.act a) 1
def pow1 (B : FB R d O) (m : ℕ) : PS R 2 d :=
  ∏ n ∈ Finset.range m, ev (n := 2) ![comp1 (B.A.act (n : O)) (pt R d 0), pt R d 0, pt R d 1] B.ph1
def pow2 (B : FB R d O) (m : ℕ) : PS R 2 d :=
  ∏ n ∈ Finset.range m, ev (n := 2) ![pt R d 0, comp1 (B.A.act (n : O)) (pt R d 1), pt R d 1] B.ph2
def hw (B : FB R d O) (p : ℕ) : Matrix (Fin d) (Fin d) R := lin (B.A.act (p : O)) p
def am (B : FB R d O) (p : ℕ) : Matrix (Fin d) (Fin d) R := bil (pow1 B p) p 1
def rhoH (B : FB R d O) (a : O) : Module.End R ((Fin d → R) × (Fin d → R)) :=
  LinearMap.prod (Matrix.toLin' (rho B a) ∘ₗ LinearMap.fst R _ _)
    (Matrix.toLin' (rho B (star a)).transpose ∘ₗ LinearMap.snd R _ _ -
      Matrix.toLin' (bil (B.ad a) 1 1).transpose ∘ₗ LinearMap.fst R _ _)
def pairH (B : FB R d O) (y y' : (Fin d → R) × (Fin d → R)) : R :=
  y'.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ y'.1 + y.1 ⬝ᵥ (bil B.sy 1 1).mulVec y'.1
def alpha (B : FB R d O) (p : ℕ) : (Fin d → R) →ₗ[R] (Fin d → R) × (Fin d → R) :=
  LinearMap.prod (Matrix.toLin' (hw B p)) (Matrix.toLin' (am B p).transpose)
def beta (B : FB R d O) (p : ℕ) : ((Fin d → R) × (Fin d → R)) →ₗ[R] (Fin d → R) :=
  Matrix.toLin' (hw B p).transpose ∘ₗ LinearMap.snd R _ _ -
    Matrix.toLin' (am B p - (hw B p).transpose * bil B.sy 1 1) ∘ₗ LinearMap.fst R _ _
structure IsMapOf {R₂ : Type} [CommRing R₂] (f : R →+* R₂) (B : FB R d O) (B₂ : FB R₂ d O) : Prop where

  F : ∀ i, B₂.G.F i = MvPowerSeries.map f (B.G.F i)

  act : ∀ a i, B₂.A.act a i = MvPowerSeries.map f (B.A.act a i)

  ph1 : B₂.ph1 = MvPowerSeries.map f B.ph1

  ph2 : B₂.ph2 = MvPowerSeries.map f B.ph2

  sy : B₂.sy = MvPowerSeries.map f B.sy

  ad : ∀ a, B₂.ad a = MvPowerSeries.map f (B.ad a)
structure IsIso (B B₂ : FB R d O) (φ ψ : Pt R 1 d) (lam : PS R 2 d) : Prop where

  c₁ : ∀ i, constantCoeff (φ i) = 0

  c₂ : ∀ i, constantCoeff (ψ i) = 0

  inv₁ : comp1 φ ψ = pt R (n := 1) d 0

  inv₂ : comp1 ψ φ = pt R (n := 1) d 0

  ax : AxOne lam

  law : comp1 φ (B₂.G.add (pt R (n := 2) d 0) (pt R d 1)) = B.G.add (comp1 φ (pt R d 0)) (comp1 φ (pt R d 1))

  act : ∀ a, comp1 φ (B₂.A.act a) = comp1 (B.A.act a) φ

  ph1 : B₂.ph1 * ev (n := 3) ![B₂.G.add (pt R d 0) (pt R d 1), pt R d 2] lam =
    ev (n := 3) ![pt R d 0, pt R d 2] lam * ev (n := 3) ![pt R d 1, pt R d 2] lam *
      ev (n := 3) ![comp1 φ (pt R d 0), comp1 φ (pt R d 1), comp1 φ (pt R d 2)] B.ph1

  ph2 : B₂.ph2 * ev (n := 3) ![pt R d 0, B₂.G.add (pt R d 1) (pt R d 2)] lam =
    ev (n := 3) ![pt R d 0, pt R d 1] lam * ev (n := 3) ![pt R d 0, pt R d 2] lam *
      ev (n := 3) ![comp1 φ (pt R d 0), comp1 φ (pt R d 1), comp1 φ (pt R d 2)] B.ph2

  sy : B₂.sy * lam = ev (n := 2) ![comp1 φ (pt R d 0), comp1 φ (pt R d 1)] B.sy *
    ev (n := 2) ![pt R d 1, pt R d 0] lam

  ad : ∀ a, B₂.ad a * ev (n := 2) ![pt R d 0, comp1 (B₂.A.act (star a)) (pt R d 1)] lam =
    ev (n := 2) ![comp1 (B₂.A.act a) (pt R d 0), pt R d 1] lam *
      ev (n := 2) ![comp1 φ (pt R d 0), comp1 φ (pt R d 1)] (B.ad a)
def transH (φ ψ : Pt R 1 d) (lam : PS R 2 d) : ((Fin d → R) × (Fin d → R)) →ₗ[R] (Fin d → R) × (Fin d → R) :=
  LinearMap.prod (Matrix.toLin' (lin φ 1) ∘ₗ LinearMap.fst R _ _)
    (Matrix.toLin' (lin ψ 1).transpose ∘ₗ
      (LinearMap.snd R _ _ + Matrix.toLin' (bil lam 1 1).transpose ∘ₗ LinearMap.fst R _ _))
def ConjInj (B : FB R d O) (p : ℕ) : Prop := Function.Injective (alpha B p)
structure Family {K : Type} [Field K] (C : ACurve K) (p d : ℕ) (O : Type) [CommRing O] [StarRing O] where

  B : FB K d O

  Bi : ∀ i : C.I, FB (C.v i).valuationSubring d O

  BK : C.I → FB K d O

  Bk : ∀ i : C.I, FB (IsLocalRing.ResidueField (C.v i).valuationSubring) d O

  mapK : ∀ i, IsMapOf (C.v i).valuationSubring.subtype (Bi i) (BK i)

  mapk : ∀ i, IsMapOf (IsLocalRing.residue _) (Bi i) (Bk i)

  inj : ∀ i, ConjInj (Bk i) p

  φ : C.I → Pt K 1 d

  ψ : C.I → Pt K 1 d

  lam : C.I → PS K 2 d

  iso : ∀ i, IsIso B (BK i) (φ i) (ψ i) (lam i)

  ae : {i | ¬ ∀ a b, C.v i (lin (φ i) 1 a b) ≤ 1 ∧ C.v i (lin (ψ i) 1 a b) ≤ 1 ∧
    C.v i (bil (lam i) 1 1 a b) ≤ 1}.Finite
theorem alpha_apply (B : FB R d O) (p : ℕ) (u : Fin d → R) :
    alpha B p u = ((hw B p).mulVec u, (am B p).transpose.mulVec u) := by
  simp [alpha]
theorem beta_apply (B : FB R d O) (p : ℕ) (y : (Fin d → R) × (Fin d → R)) :
    beta B p y = (hw B p).transpose.mulVec y.2 -
      (am B p - (hw B p).transpose * bil B.sy 1 1).mulVec y.1 := by
  simp [beta, Matrix.toLin'_apply, Matrix.sub_mulVec]
def pairHL (B : FB R d O) : ((Fin d → R) × (Fin d → R)) →ₗ[R] ((Fin d → R) × (Fin d → R)) →ₗ[R] R :=
  LinearMap.mk₂ R (pairH B)
    (fun a b c => by simp only [pairH, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring)
    (fun r a b => by
      simp only [pairH, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)
    (fun a b c => by
      simp only [pairH, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Matrix.mulVec_add]; ring)
    (fun r a b => by
      simp only [pairH, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Matrix.mulVec_smul]; ring)
theorem bil_one_eq_zero {m : ℕ} (hm : m ≠ 0) (n : ℕ) : bil (1 : PS R 2 d) m n = 0 := by
  ext i j
  simp only [bil, MvPowerSeries.coeff_one, Matrix.zero_apply]
  rw [if_neg]
  intro h
  have h0 := congrArg (fun f => f ((0 : Fin 2), i)) h
  simp at h0
  exact hm h0
section Gauge
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
def toHk (h : PS k 2 d) (y : (Fin d → R) × (Fin d → R)) : (Fin d → k) × (Fin d → k) :=
  (fun i => algebraMap R k (y.1 i),
    fun i => algebraMap R k (y.2 i) - (sg1 k h).mulVec (fun j => algebraMap R k (y.1 j)) i)
end Gauge
example (G : FGLaw R 1) (A : OAct O G) : pairH (FB.triv G A) (![1], 0) (0, ![1]) = 1 := by
  simp [pairH]
example (G : FGLaw R 1) (A : OAct O G) : pairH (FB.triv G A) (0, ![1]) (![1], 0) = -1 := by
  simp [pairH]
example (G : FGLaw R d) (A : OAct O G) (p : ℕ) (hp : p ≠ 0) (y : (Fin d → R) × (Fin d → R)) :
    beta (FB.triv G A) p y = (hw (FB.triv G A) p).transpose.mulVec y.2 ∧
      alpha (FB.triv G A) p y.1 = ((hw (FB.triv G A) p).mulVec y.1, 0) := by
  have h1 : am (FB.triv G A) p = 0 := by
    have : pow1 (FB.triv G A) p = 1 := by simp [pow1, FB.triv]
    rw [am, this, bil_one_eq_zero hp]
  have h2 : bil (FB.triv G A).sy 1 1 = 0 := bil_one_eq_zero one_ne_zero 1
  simp [beta_apply, alpha_apply, h1, h2]
example (c : R) : bil (1 + C c * X ((0 : Fin 2), (0 : Fin 1)) * X ((1 : Fin 2), (0 : Fin 1)) : PS R 2 1) 1 1 0 0 = c := by
  have := congrFun (congrFun (bil_one_eq_zero (R := R) (d := 1) one_ne_zero 1) 0) 0
  rw [bil] at this ⊢
  rw [map_add, this, mul_assoc, coeff_C_mul, X_def, X_def, monomial_mul_monomial, coeff_monomial_same]
  simp
end GlobalTheory.CompanionTheory.Ar.Conj


