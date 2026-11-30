-- Prove2me | Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgebraicSectionOfHolomorphicTheta
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgebraicSectionOfHolomorphicTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:03:23.368412+00:00
-- url     : https://prove2.me/theorems/bb1687d6-0af9-5b4d-acd6-0af2f2c43700
-- title:
--   Exists Algebraic Section Of Holomorphic Theta
-- statement:
--   Definitions and structural lemmas for Exists Algebraic Section Of Holomorphic Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAlgebraicSectionOfHolomorphicTheta.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAVStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotientStatement
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecLbPowDivNeZeroStatement
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_b1.hex_02.Thm_P2M_GlobalTheory_valAt__pow_e372e8ea15a8
import Theorems.hex_25.hex_91.Thm_P2M_GlobalTheory_valAt__units_inv_d8876f25a60d
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.HolSecAlg
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}
def transport {L N : LB A.left} (u₀ : HolUnif A L g) (u : HolUnif A N g) (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (hF : ∀ z, u.ex (F z) = u₀.ex z) : HolUnif A N g where
  ex := u₀.ex
  ex_add := u₀.ex_add
  ex_onto := u₀.ex_onto
  Λ := u₀.Λ
  ker := u₀.ker
  discrete := u₀.discrete
  full := u₀.full
  hol := u₀.hol
  fr i z := u.fr i (F z)
  fr_hol i := (u.fr_hol i).comp (LinearMap.toContinuousLinearMap F).differentiable.differentiableOn
    (fun z hz => by
      change ⊤ ≤ (u.ex (F z)).left ⁻¹ᵁ N.U i
      rw [hF]; exact hz)
  fr_ne i z hz := u.fr_ne i (F z) (by rw [hF]; exact hz)
  fr_compat i j z hz := by
    rw [← hF] at hz ⊢
    exact u.fr_compat i j (F z) hz
theorem val_res_unit {X : Scheme.{0}} (x : Sp ℂ ⟶ X) {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)ˣ)
    (hV : ⊤ ≤ x ⁻¹ᵁ V) : valAt' x V (res h a).val = valAt' x U a.val :=
  valAt'_map x _ _ hV
def divUnif {L N : LB A.left} (u₀ : HolUnif A L g) (u : HolUnif A N g) (hu : u.ex = u₀.ex) (n : ℕ) :
    HolUnif A (LB.div (lbPow L n) N) g where
  ex := u₀.ex
  ex_add := u₀.ex_add
  ex_onto := u₀.ex_onto
  Λ := u₀.Λ
  ker := u₀.ker
  discrete := u₀.discrete
  full := u₀.full
  hol := u₀.hol
  fr p z := u₀.fr (p.1 PUnit.unit) z ^ n * (u.fr p.2 z)⁻¹
  fr_hol p := by
    have h1 : ∀ z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (LB.div (lbPow L n) N).U p →
        ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ L.U (p.1 PUnit.unit) := fun z hz =>
      Cartier.lbPow_U L n p.1 ▸ ((top_le_preimage_inf _ _ _).1 hz).1
    have h2 : ∀ z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (LB.div (lbPow L n) N).U p →
        ⊤ ≤ (u.ex z).left ⁻¹ᵁ N.U p.2 := fun z hz =>
      hu ▸ ((top_le_preimage_inf _ _ _).1 hz).2
    exact (((u₀.fr_hol _).mono h1).pow n).mul
      (((u.fr_hol _).mono h2).inv fun z hz => u.fr_ne _ z (h2 z hz))
  fr_ne p z hz := by
    obtain ⟨h1, h2⟩ := (top_le_preimage_inf _ _ _).1 hz
    exact mul_ne_zero (pow_ne_zero _ (u₀.fr_ne _ z (Cartier.lbPow_U L n p.1 ▸ h1)))
      (inv_ne_zero (u.fr_ne _ z (hu ▸ h2)))
  fr_compat p q z hz := by
    obtain ⟨hp, hq⟩ := (top_le_preimage_inf _ _ _).1 hz
    obtain ⟨hp1, hp2⟩ := (top_le_preimage_inf _ _ _).1 hp
    obtain ⟨hq1, hq2⟩ := (top_le_preimage_inf _ _ _).1 hq
    have h1 : ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ ((lbPow L n).U p.1 ⊓ (lbPow L n).U q.1) :=
      (top_le_preimage_inf _ _ _).2 ⟨hp1, hq1⟩
    have h1' : ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (L.U (p.1 PUnit.unit) ⊓ L.U (q.1 PUnit.unit)) :=
      (top_le_preimage_inf _ _ _).2 ⟨Cartier.lbPow_U L n p.1 ▸ hp1, Cartier.lbPow_U L n q.1 ▸ hq1⟩
    have h2 : ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (N.U p.2 ⊓ N.U q.2) :=
      (top_le_preimage_inf _ _ _).2 ⟨hp2, hq2⟩
    have e1 := u₀.fr_compat _ _ z h1'
    have e2 := u.fr_compat _ _ z (hu ▸ h2)
    rw [hu] at e2
    have e3 : valAt' (u₀.ex z).left _ ((LB.div (lbPow L n) N).g p q).val =
        valAt' (u₀.ex z).left _ (L.g (p.1 PUnit.unit) (q.1 PUnit.unit)).val ^ n *
          (valAt' (u₀.ex z).left _ (N.g p.2 q.2).val)⁻¹ := by
      refine (valAt'_mul _ _ _ _).trans ?_
      refine congrArg₂ (· * ·) ((val_res_unit _ _ _ hz).trans ?_)
        ((valAt'_units_inv _ hz _).trans (congrArg _ (val_res_unit _ _ _ hz)))
      have e4 := congrArg (fun a => valAt' (u₀.ex z).left _ (Units.val a)) (Cartier.lbPow_g L n p.1 q.1)
      refine e4.trans ?_
      rw [Units.val_pow_eq_pow_val]
      refine (valAt'_pow _ h1 _ _).trans ?_
      exact congrArg (· ^ n) (val_res_unit _ _ _ h1)
    rw [e3, e1, e2, mul_pow, mul_inv]
    ring
end GlobalTheory.HolSecAlg
namespace GlobalTheory
end GlobalTheory


