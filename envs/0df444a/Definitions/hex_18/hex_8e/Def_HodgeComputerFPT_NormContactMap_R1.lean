-- Prove2me | Definitions.hex_18.hex_8e.Def_HodgeComputerFPT_NormContactMap_R1
-- name    : HodgeComputerFPT_NormContactMap_R1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:08:31.091161+00:00
-- url     : https://prove2.me/theorems/188e27ed-e0f3-5ea1-b561-6b42bfc06f80
-- title:
--   HodgeComputer definitions: NormContactMap R1
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMap_R1` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_ae.hex_f5.Def_HodgeComputerFPT_NormContactMap_R1Pre
import Theorems.hex_82.hex_83.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_smoothOpenDenom

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

theorem exists_smoothOpenDenom :
    ∃ s : O0Ring, s ≠ 0 ∧
      (∀ j : Fin 45, ∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
          algebraMap O0Ring LGamma a) ∧
      (∃ (a : O0Ring) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k =
          algebraMap O0Ring LGamma a * algebraMap ZPoly LGamma (deltaJac * deltaC0 * deltaArt)) ∧
      (∃ (a : O0Ring),
        algebraMap O0Ring LGamma s = algebraMap O0Ring LGamma a * tParamL) ∧
      (∀ b : O0Ring, ∃ (n : R0) (k : ℕ),
        (algebraMap O0Ring LGamma s) ^ k * algebraMap O0Ring LGamma b = r0ToLGamma n) ∧
      (∃ (r : R0), r0ToLGamma r = algebraMap O0Ring LGamma s) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smoothOpenDenom

def sOpen : O0Ring := Classical.choose exists_smoothOpenDenom

theorem sOpen_ne_zero : sOpen ≠ 0 := (Classical.choose_spec exists_smoothOpenDenom).1

theorem sOpen_clears_zVar (j : Fin 45) :
    ∃ (a : O0Ring) (k : ℕ),
      (algebraMap O0Ring LGamma sOpen) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
        algebraMap O0Ring LGamma a :=
  (Classical.choose_spec exists_smoothOpenDenom).2.1 j

theorem sOpen_div_deltaSeed :
    ∃ (a : O0Ring) (k : ℕ),
      (algebraMap O0Ring LGamma sOpen) ^ k =
        algebraMap O0Ring LGamma a * algebraMap ZPoly LGamma deltaSeed :=
  (Classical.choose_spec exists_smoothOpenDenom).2.2.1

theorem sOpen_div_tParam :
    ∃ (a : O0Ring),
      algebraMap O0Ring LGamma sOpen = algebraMap O0Ring LGamma a * tParamL :=
  (Classical.choose_spec exists_smoothOpenDenom).2.2.2.1

theorem sOpen_clears_O0_to_R0 (b : O0Ring) :
    ∃ (n : R0) (k : ℕ),
      (algebraMap O0Ring LGamma sOpen) ^ k * algebraMap O0Ring LGamma b = r0ToLGamma n :=
  (Classical.choose_spec exists_smoothOpenDenom).2.2.2.2.1 b

/-- Representative `sOpenR0 ∈ R₀` of `sOpen`. -/
def sOpenR0 : R0 := Classical.choose (Classical.choose_spec exists_smoothOpenDenom).2.2.2.2.2

theorem r0ToLGamma_sOpenR0 : r0ToLGamma sOpenR0 = algebraMap O0Ring LGamma sOpen :=
  Classical.choose_spec (Classical.choose_spec exists_smoothOpenDenom).2.2.2.2.2

theorem sOpenR0_ne_zero : sOpenR0 ≠ 0 := by
  intro h0
  have h1 := r0ToLGamma_sOpenR0
  rw [h0, map_zero] at h1
  exact sOpen_ne_zero (o0_algebraMap_injective (h1.symm.trans (map_zero _).symm))

/-- Smooth affine open coordinate ring `R₁ = O0Ring[1 / sOpen]`. -/
def R1 : Type := Localization.Away sOpen

instance : CommRing R1 := inferInstanceAs (CommRing (Localization.Away sOpen))
instance : Algebra O0Ring R1 := inferInstanceAs (Algebra O0Ring (Localization.Away sOpen))
instance : IsLocalization.Away sOpen R1 :=
  inferInstanceAs (IsLocalization.Away sOpen (Localization.Away sOpen))
instance : IsDomain R1 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors R1
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr sOpen_ne_zero))
instance : Algebra K R1 :=
  ((algebraMap O0Ring R1).comp (algebraMap K O0Ring)).toAlgebra
instance : IsScalarTower K O0Ring R1 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Canonical embedding `R₁ ↪ L_Γ`. -/
def r1ToLGamma : R1 →+* LGamma :=
  IsLocalization.Away.lift sOpen (g := algebraMap O0Ring LGamma)
    (isUnit_iff_ne_zero.mpr (fun h0 => sOpen_ne_zero (o0_algebraMap_injective (h0.trans (map_zero _).symm))))

theorem r1ToLGamma_algebraMap (a : O0Ring) :
    r1ToLGamma (algebraMap O0Ring R1 a) = algebraMap O0Ring LGamma a :=
  IsLocalization.Away.lift_eq sOpen _ a

theorem r1ToLGamma_algebraMap_K (c : K) :
    r1ToLGamma (algebraMap K R1 c) = algebraMap K LGamma c := by
  rw [IsScalarTower.algebraMap_apply K O0Ring R1, r1ToLGamma_algebraMap]
  exact (IsScalarTower.algebraMap_apply K O0Ring LGamma c).symm

theorem r1ToLGamma_injective : Function.Injective r1ToLGamma := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpen) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpen) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers sOpen := ⟨sOpen ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers sOpen := ⟨sOpen ^ k2, ⟨k2, rfl⟩⟩
  have hmul : r1ToLGamma (algebraMap O0Ring R1 (a1 * sOpen ^ k2)) =
      r1ToLGamma (algebraMap O0Ring R1 (a2 * sOpen ^ k1)) := by
    have h1 : algebraMap O0Ring R1 a1 =
        IsLocalization.mk' R1 a1 m1 * algebraMap O0Ring R1 (sOpen ^ k1) :=
      (IsLocalization.mk'_spec' R1 a1 m1).symm.trans (mul_comm _ _)
    have h2 : algebraMap O0Ring R1 a2 =
        IsLocalization.mk' R1 a2 m2 * algebraMap O0Ring R1 (sOpen ^ k2) :=
      (IsLocalization.mk'_spec' R1 a2 m2).symm.trans (mul_comm _ _)
    simp only [map_mul, h1, h2]
    change (r1ToLGamma (IsLocalization.mk' R1 a1 m1) * r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k1))) *
        r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k2)) =
      (r1ToLGamma (IsLocalization.mk' R1 a2 m2) * r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k2))) *
        r1ToLGamma (algebraMap O0Ring R1 (sOpen ^ k1))
    rw [hxy]; ring
  rw [r1ToLGamma_algebraMap, r1ToLGamma_algebraMap] at hmul
  have heq : a1 * sOpen ^ k2 = a2 * sOpen ^ k1 := o0_algebraMap_injective hmul
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap O0Ring R1) (by
    change sOpen ^ k2 * a1 = sOpen ^ k1 * a2
    rw [mul_comm, mul_comm (sOpen ^ k1), heq])

/-- The 45 norm-contact coordinates `z_j ∈ R₁`. -/
def zVarsR1 (j : Fin 45) : R1 :=
  let a := Classical.choose (sOpen_clears_zVar j)
  let k := Classical.choose (Classical.choose_spec (sOpen_clears_zVar j))
  IsLocalization.mk' R1 a (⟨sOpen ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers sOpen)

theorem r1ToLGamma_zVarsR1 (j : Fin 45) :
    r1ToLGamma (zVarsR1 j) = algebraMap ZPoly LGamma (MvPolynomial.X j) := by
  let a := Classical.choose (sOpen_clears_zVar j)
  let k := Classical.choose (Classical.choose_spec (sOpen_clears_zVar j))
  have hspec : (algebraMap O0Ring LGamma sOpen) ^ k * algebraMap ZPoly LGamma (MvPolynomial.X j) =
      algebraMap O0Ring LGamma a :=
    Classical.choose_spec (Classical.choose_spec (sOpen_clears_zVar j))
  have hsne : (algebraMap O0Ring LGamma sOpen) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => sOpen_ne_zero (o0_algebraMap_injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hsne
  rw [hspec]
  have hmk : algebraMap O0Ring R1 (sOpen ^ k) * zVarsR1 j = algebraMap O0Ring R1 a :=
    IsLocalization.mk'_spec' R1 a (⟨sOpen ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers sOpen)
  have hmap := congrArg r1ToLGamma hmk
  rw [map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, map_pow] at hmap
  exact hmap

/-- Canonical embedding `ℂ[z_0..z_44] ↪ R₁`. -/
def zPolyToR1 : ZPoly →+* R1 :=
  MvPolynomial.eval₂Hom ((algebraMap K R1).comp (algebraMap ℂ K)) zVarsR1

theorem r1ToLGamma_zPolyToR1 (p : ZPoly) :
    r1ToLGamma (zPolyToR1 p) = algebraMap ZPoly LGamma p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : zPolyToR1 (MvPolynomial.C c) = algebraMap K R1 (algebraMap ℂ K c) :=
      MvPolynomial.eval₂Hom_C _ _ c
    rw [hC, r1ToLGamma_algebraMap_K]
    have h1 : algebraMap ℂ K c = algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c) :=
      IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly K c
    rw [h1]
    change kToLGamma (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c)) = _
    rw [kToLGamma_algebraMap]
    simp [psiPullback]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    have hX : zPolyToR1 (MvPolynomial.X j) = zVarsR1 j := MvPolynomial.eval₂Hom_X' _ _ j
    rw [map_mul, map_mul, map_mul, ih, hX, r1ToLGamma_zVarsR1]

theorem zPolyToR1_injective : Function.Injective zPolyToR1 := fun p q h =>
  IsFractionRing.injective ZPoly LGamma (by
    rw [← r1ToLGamma_zPolyToR1, ← r1ToLGamma_zPolyToR1, h])

theorem zPolyToR1_comp_psiPullback (a : FptSymbols.ParamPoly) :
    zPolyToR1 (psiPullback ℂ a) = algebraMap K R1 (algebraMap FptSymbols.ParamPoly K a) := by
  apply r1ToLGamma_injective
  rw [r1ToLGamma_zPolyToR1, r1ToLGamma_algebraMap_K]
  exact (kToLGamma_algebraMap a).symm

/-- Canonical `K`-algebra embedding `R₀ ↪ R₁`. -/
def r0ToR1 : R0 →+* R1 :=
  IsLocalization.lift (M := psiSubmonoid) (g := zPolyToR1) (by
    rintro ⟨_, p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at hp
    change IsUnit (zPolyToR1 (psiPullback ℂ p))
    rw [zPolyToR1_comp_psiPullback]
    have hpK : algebraMap FptSymbols.ParamPoly K p ≠ 0 :=
      fun h0 => hp (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hpK).map (algebraMap K R1))

theorem r0ToR1_algebraMap (p : ZPoly) : r0ToR1 (algebraMap ZPoly R0 p) = zPolyToR1 p :=
  IsLocalization.lift_eq (M := psiSubmonoid) _ p

theorem r1ToLGamma_r0ToR1 (x : R0) : r1ToLGamma (r0ToR1 x) = r0ToLGamma x := by
  obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid x
  dsimp only
  have hmne : algebraMap ZPoly LGamma m.1 ≠ 0 :=
    fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp (psiSubmonoid_le_nonZeroDivisors m.2)
      (IsFractionRing.injective ZPoly LGamma (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ hmne
  have hspec := IsLocalization.mk'_spec' R0 p m
  have h1 := congrArg (fun u => r1ToLGamma (r0ToR1 u)) hspec
  have h2 := congrArg r0ToLGamma hspec
  simp only [map_mul, r0ToR1_algebraMap, r1ToLGamma_zPolyToR1, r0ToLGamma_algebraMap] at h1 h2
  rw [h1, h2]

theorem r0ToR1_injective : Function.Injective r0ToR1 := fun x y h =>
  r0ToLGamma_injective (by rw [← r1ToLGamma_r0ToR1, ← r1ToLGamma_r0ToR1, h])

theorem r0ToR1_sOpenR0 : r0ToR1 sOpenR0 = algebraMap O0Ring R1 sOpen := by
  apply r1ToLGamma_injective
  rw [r1ToLGamma_r0ToR1, r0ToLGamma_sOpenR0, r1ToLGamma_algebraMap]

theorem r0ToR1_algebraMap_K (c : K) : r0ToR1 (algebraMap K R0 c) = algebraMap K R1 c := by
  apply r1ToLGamma_injective
  rw [r1ToLGamma_r0ToR1, r1ToLGamma_algebraMap_K]
  rfl

/-- `K`-algebra hom `R₀ →ₐ[K] R₁`. -/
def r0ToR1Alg : R0 →ₐ[K] R1 where
  __ := r0ToR1
  commutes' := r0ToR1_algebraMap_K

/-- `K`-algebra isomorphism `R₀[1/sOpenR0] ≃ₐ[K] R₁ = O0Ring[1/sOpen]`. -/
def locR0ToR1 : Localization.Away sOpenR0 →+* R1 :=
  IsLocalization.Away.lift (S := Localization.Away sOpenR0) sOpenR0 (g := r0ToR1) (by
    rw [r0ToR1_sOpenR0]
    exact IsLocalization.Away.algebraMap_isUnit sOpen)

theorem locR0ToR1_algebraMap (x : R0) :
    locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) x) = r0ToR1 x :=
  IsLocalization.Away.lift_eq (S := Localization.Away sOpenR0) sOpenR0 _ x

theorem isUnit_zPolyToR1_deltaSeed : IsUnit (zPolyToR1 deltaSeed) := by
  obtain ⟨a, k, hak⟩ := sOpen_div_deltaSeed
  have heq : (algebraMap O0Ring R1 sOpen) ^ k = algebraMap O0Ring R1 a * zPolyToR1 deltaSeed := by
    apply r1ToLGamma_injective
    rw [map_pow, map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, r1ToLGamma_zPolyToR1, hak]
  have hu : IsUnit ((algebraMap O0Ring R1 sOpen) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit sOpen).pow k
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem isUnit_zPolyToR1_deltaJac : IsUnit (zPolyToR1 deltaJac) := by
  have hu := isUnit_zPolyToR1_deltaSeed
  simp only [deltaSeed, map_mul] at hu
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)

theorem isUnit_zPolyToR1_deltaC0 : IsUnit (zPolyToR1 deltaC0) := by
  have hu := isUnit_zPolyToR1_deltaSeed
  simp only [deltaSeed, map_mul] at hu
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)

theorem isUnit_zPolyToR1_deltaArt : IsUnit (zPolyToR1 deltaArt) := by
  have hu := isUnit_zPolyToR1_deltaSeed
  simp only [deltaSeed, map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

def tParamR1 : R1 := zVarsR1 ⟨43, by omega⟩

theorem isUnit_tParamR1 : IsUnit tParamR1 := by
  obtain ⟨a, ha⟩ := sOpen_div_tParam
  have heq : algebraMap O0Ring R1 sOpen = algebraMap O0Ring R1 a * tParamR1 := by
    apply r1ToLGamma_injective
    rw [map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, tParamR1, r1ToLGamma_zVarsR1, ha]
    rfl
  have hu : IsUnit (algebraMap O0Ring R1 sOpen) := IsLocalization.Away.algebraMap_isUnit sOpen
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- Canonical injective ring hom `b0ToR1 : B₀ ↪ R₁`. -/
def b0ToR1 : B0 →+* R1 :=
  IsLocalization.Away.lift deltaSeed (g := zPolyToR1) isUnit_zPolyToR1_deltaSeed

theorem b0ToR1_algebraMap (p : ZPoly) : b0ToR1 (algebraMap ZPoly B0 p) = zPolyToR1 p :=
  IsLocalization.Away.lift_eq deltaSeed _ p

theorem b0ToR1_injective : Function.Injective b0ToR1 := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers deltaSeed) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers deltaSeed) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers deltaSeed := ⟨deltaSeed ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers deltaSeed := ⟨deltaSeed ^ k2, ⟨k2, rfl⟩⟩
  have hmul : zPolyToR1 (a1 * deltaSeed ^ k2) = zPolyToR1 (a2 * deltaSeed ^ k1) := by
    have h1 : algebraMap ZPoly B0 a1 =
        IsLocalization.mk' B0 a1 m1 * algebraMap ZPoly B0 (deltaSeed ^ k1) :=
      (IsLocalization.mk'_spec' B0 a1 m1).symm.trans (mul_comm _ _)
    have h2 : algebraMap ZPoly B0 a2 =
        IsLocalization.mk' B0 a2 m2 * algebraMap ZPoly B0 (deltaSeed ^ k2) :=
      (IsLocalization.mk'_spec' B0 a2 m2).symm.trans (mul_comm _ _)
    rw [← b0ToR1_algebraMap, ← b0ToR1_algebraMap]
    simp only [map_mul, h1, h2]
    change (b0ToR1 (IsLocalization.mk' B0 a1 m1) * b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k1))) *
        b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k2)) =
      (b0ToR1 (IsLocalization.mk' B0 a2 m2) * b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k2))) *
        b0ToR1 (algebraMap ZPoly B0 (deltaSeed ^ k1))
    rw [hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap ZPoly B0) (by
    change deltaSeed ^ k2 * a1 = deltaSeed ^ k1 * a2
    rw [mul_comm, mul_comm (deltaSeed ^ k1), zPolyToR1_injective hmul])

/-- The universal norm-contact polynomials lifted to `R₁[a, b, c, d]`. -/
def Q1_R1 : MvPolynomial (Fin 4) R1 := polyQ1 zVarsR1
def Q2_R1 : MvPolynomial (Fin 4) R1 := polyQ2 zVarsR1
def g2_R1 : MvPolynomial (Fin 4) R1 := polyG2 zVarsR1
def A_R1 : MvPolynomial (Fin 4) R1 := polyA zVarsR1
def B_R1 : MvPolynomial (Fin 4) R1 := polyB zVarsR1
def h_R1 : MvPolynomial (Fin 4) R1 := polyCurveH zVarsR1

/-- Bundled smooth-open localization bijection, derivation existence, and Kähler trivialization property. -/
structure R1DerBundle : Prop where
  locR0ToR1_bijective : Function.Bijective locR0ToR1
  psiPoly_zVarsR1_eq_genericH :
    psiPoly zVarsR1 = MvPolynomial.map (algebraMap K R1) FptSymbols.genericH
  exists_derR1 :
    ∃ D : Derivation K R1 R1,
      ∀ j : Fin 45, D (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1
  kaehler_D_eq_der_smul :
    ∀ (D : Derivation K R1 R1),
      (∀ j : Fin 45, D (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1) →
      ∀ x : R1, KaehlerDifferential.D K R1 x = D x • KaehlerDifferential.D K R1 tParamR1

end FptNormContactMap


