-- Prove2me | solution 1 for GlobalTheory.TorusFamilyTheta.exists_holomorphic_thetaConstants
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:54:35.160592+00:00
-- url     : https://prove2.me/submissions/41a3c116-25c1-4fc9-861a-e0055339fa3f

import Mathlib
import Definitions.hex_25.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoordsExistsUnit
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_39.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThEqClassicalThetaFunctionValues
import Definitions.hex_bb.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaHolomorphic
import Definitions.hex_b9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjoint
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicThetaConstants
import Theorems.hex_2c.hex_64.Thm_GlobalTheory_HolTheta_exists_theta_holomorphic
import Theorems.hex_06.hex_c4.Thm_GlobalTheory_ThetaClassical_hasTh_classical
import Theorems.hex_a7.hex_f8.Thm_GlobalTheory_ThetaObjCompare_toTh_lev
import Theorems.hex_b5.hex_cb.Thm_GlobalTheory_TorusFamilyTheta_lattice_properties
import Theorems.hex_ab.hex_3a.Thm_GlobalTheory_TorusFamilyTheta_matrix_eq_of_im
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
namespace GlobalTheory.ThetaObjCompare
section Weil
open Out
variable {S : Scheme.{0}} (P : PolAV S) {k : ℕ} {T : Over S}
end Weil
end GlobalTheory.ThetaObjCompare
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
namespace GlobalTheory.ThetaObjCompare
section Objects
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o} {s' : S' ⟶ Sp o}
variable [NeZero k]
end Objects
end GlobalTheory.ThetaObjCompare
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels GlobalTheory.ThetaObjCompare
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TorusFamilyTheta
theorem solution : ∀ (o : Type) [CommRing o] (g N' : ℕ) [NeZero N'] (J : Type) (b : TBase o (N' ^ 2)) (em : o →+* ℂ) (Ef : LinearMap.BilinForm ℤ (Lat g)) (τ : J → (Lat g →ₗ[ℤ] Lat g)) (χ : Lat g → ℂ) (tl : Lab g (N' ^ 2) → Lat g) (d : ℕ) (U : Set (Fin d → ℂ)) (P : (Fin d → ℂ) → (Lat g →+ (Fin g → ℂ))), Odd N' → IsOpen U → (∀ l, DifferentiableOn ℂ (fun z => P z l) U) → (∀ z ∈ U, ∃ t : TObj g (N' ^ 2) J b (spMap em), IsTorusOf Ef χ tl τ (P z) (toTh t)) → ∃ θ : (Fin d → ℂ) → Ix g (N' ^ 2) → ℂ, (∀ a, DifferentiableOn ℂ (fun z => θ z a) U) ∧ ∀ z ∈ U, ∀ t : TObj g (N' ^ 2) J b (spMap em), IsTorusOf Ef χ tl τ (P z) (toTh t) → t.HasTh (𝟙 _) (θ z) := by
  intro o _ g N' _ J b em Ef τ χ tl d U P hN hU hP hex
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ => differentiableOn_empty, fun _ h => absurd h (Set.notMem_empty _)⟩
  have hH : ∀ z, ∃ Hm : Matrix (Fin g) (Fin g) ℂ, z ∈ U → (Function.Injective (P z) ∧ DiscreteTopology (P z).range ∧
      Submodule.span ℝ (Set.range (P z)) = ⊤ ∧ Hm.IsHermitian ∧ (∀ w : Fin g → ℂ, w ≠ 0 → 0 < (hermForm Hm w w).re) ∧
      ∀ x y, (hermForm Hm (P z x) (P z y)).im = Ef x y) ∧ Function.Bijective Ef ∧
      (∀ x, χ x = 1 ∨ χ x = -1) ∧ ∀ x y, χ (x + y) = χ x * χ y * (-1) ^ Ef x y := fun z => by
    by_cases hz : z ∈ U
    · obtain ⟨t, u, Hm, χ', hi, hΛ, hA, hχ, hE, -⟩ := hex z hz
      obtain ⟨h₁, h₂, h₃⟩ := lattice_properties t.pol u hi hΛ hA hχ hE
      exact ⟨Hm, fun _ => ⟨⟨hi, h₁, h₂, hA.1, hA.2.1, hE⟩, h₃⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose Hm hH using hH
  obtain ⟨-, hb, h₁, h₂⟩ := hH z₀ hz₀
  obtain ⟨θ, hθ, hhol⟩ := HolTheta.exists_theta_holomorphic (Lat g) Ef χ g d N' U P Hm hN.pos hb h₁ h₂ hU hP
    fun z hz => (hH z hz).1
  let lam : Fin (2 * g) → Lat g := fun i => tl ((labEquiv g _).symm (Pi.single i 1))
  let x : Ix g (N' ^ 2) → Lat g := fun a => ∑ i, ((a i).val : ℤ) • lam i
  refine ⟨fun z a => χ (x a) * (Complex.exp (-(Real.pi / 2 / (N' : ℂ) ^ 2) * hermForm (Hm z) (P z (x a)) (P z (x a))) *
    θ z ((N' : ℂ)⁻¹ • P z (x a))), fun a => (hhol (x a)).const_mul _, ?_⟩
  rintro z hz t ⟨u, Hm', χ', -, hΛ, hA, hχ, hE, hlev, -⟩
  obtain rfl : Hm z = Hm' := matrix_eq_of_im (hH z hz).1.2.2.1 (by
    rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩
    rw [hE, (hH z hz).1.2.2.2.2.2])
  obtain ⟨hne, hdiff, hfe⟩ := hθ z hz
  let lam' : Fin (2 * g) → u.Λ := fun i => ⟨P z (lam i), (hΛ _).2 ⟨_, rfl⟩⟩
  have hth : u.IsThetaFn (Hm z) χ' 1 (θ z) := by
    refine ⟨hdiff, fun l w => ?_⟩
    obtain ⟨y, hy⟩ := (hΛ l).1 l.2
    rw [pow_one, hχ y l hy, hy, hfe]
  have key := ThetaClassical.hasTh_classical abelianSchemeLaws_all.1 abelianSchemeLaws_all.2 thetaUnifAV_all
    o g N' J b em t u (Hm z) χ' (θ z) lam' hN hA hth hne fun i => by
      have e := hlev ((labEquiv g _).symm (Pi.single i 1))
      rw [toTh_lev, lab_single, Nat.cast_pow] at e
      exact congrArg (fun f => f.left) e
  have hx : ∀ a : Ix g (N' ^ 2), ∑ i, ((a i).val : ℂ) • (lam' i : Fin g → ℂ) = P z (x a) := fun a => by
    simp only [x, lam', map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [natCast_zsmul, Nat.cast_smul_eq_nsmul]
  have hx' : ∀ a : Ix g (N' ^ 2), χ' (∑ i, ((a i).val : ℤ) • lam' i) = χ (x a) := fun a => by
    refine hχ _ _ ?_
    simp only [x, lam', map_sum, map_zsmul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  simp only [hx, hx'] at key
  convert key using 2 with a
  exact (_root_.mul_assoc _ _ _).symm
