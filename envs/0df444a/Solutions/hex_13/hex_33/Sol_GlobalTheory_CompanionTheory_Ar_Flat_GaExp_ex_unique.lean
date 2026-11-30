-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GaExp.ex_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:16:57.404074+00:00
-- url     : https://prove2.me/submissions/fc824945-8823-4b46-a3f0-5cd8e28c212c

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_25.hex_e4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHolPtsOfFamExp
import Theorems.hex_03.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GaExp_isHolPts_of_famExp
import Theorems.hex_67.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GaExp_dir_unique
import Theorems.hex_10.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_linear_lift_of_additive_family
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GaExp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G] {g n : ℕ} {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GaExp
theorem _root_.solution [IsCommMonObj G] (e e' : FamExp G M B ψ) {b : Fin n → ℂ} (hb : b ∈ B) : e.ex b = e'.ex b := by
  have hB : IsOpen B := (isHolPts_of_famExp e).1
  obtain ⟨h, -, hh⟩ := exists_linear_lift_of_additive_family R G g n M B ψ e g B e'.ex hB subset_rfl
    e'.add e'.hol
  obtain ⟨h1, -, h3⟩ := hh b hb
  have hid : h b = LinearMap.id := by
    refine (Pi.basisFun ℂ (Fin g)).ext fun a => ?_
    simp only [Pi.basisFun_apply, LinearMap.id_apply]
    exact dir_unique e hb ((h3 _ _).1 (e'.diff b hb a)) (e.diff b hb a)
  funext z
  have := h1 z
  rw [hid, LinearMap.id_apply] at this
  exact this
end GlobalTheory.CompanionTheory.Ar.Flat.GaExp
