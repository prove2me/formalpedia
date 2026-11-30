-- Prove2me | solution 1 for GlobalTheory.CMSpreadCompare.exists_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:51:53.580092+00:00
-- url     : https://prove2.me/submissions/0f4bd98a-ab82-406f-b3c0-bc7905f46d72

import Mathlib
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_27.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPicardGroup
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOfFinOrderOfQuadratic
import Theorems.hex_e1.hex_b4.Thm_GlobalTheory_CMSpreadCompare_exists_pointEquiv
import Theorems.hex_47.hex_03.Thm_GlobalTheory_CMSpreadCompare_isHolTo_precomp
import Theorems.hex_31.hex_87.Thm_GlobalTheory_FibreUnif_isHolTo_of_isPullback
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_24.hex_d9.Thm_GlobalTheory_existsUnique_linear_lift_of_isHolTo
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {k : Type} [Field k] {κ : k →+* ℂ} {A : Over (Sp k)} [GrpObj A] {PC : Out.PolAV (Sp ℂ)}
  {ψ : PC.A.left ⟶ A.left} (hψ : IsGrpPullback PC.A A (spMap κ) ψ) (u : HolUnif PC.A PC.L PC.g)
include hψ
namespace GlobalTheory.CMSpreadCompare
theorem _root_.solution (hg : PC.g = 1) (hu : IsThetaUnif u) {e : ℂ → (Over.mk (spMap κ) ⟶ A)}
    (he : IsCMUnif H κ A e) : ∃ c : ℂ, c ≠ 0 ∧ ∀ z, (e z).left = (u.ex fun _ => c * z).left ≫ ψ := by
  obtain ⟨p, hp⟩ := exists_pointEquiv hψ (𝟙_ _) (s := spMap κ) (Category.id_comp _).symm
  obtain ⟨_, _, _, -, h₁, h₂, -⟩ := hu
  have hp' : ∀ z, (p.symm (e z)).left ≫ ψ = (e z).left := fun z => by rw [← hp, p.apply_symm_apply]
  obtain ⟨F, hF, -⟩ := existsUnique_linear_lift_of_isHolTo PC.A PC.isAb PC.L PC.g 1 u h₁ h₂
    (fun z => p.symm (e (z 0))) (fun z w => by rw [← map_mul, ← he.1]; rfl)
    (FibreUnif.isHolTo_of_isPullback hψ.1 (fun z => Over.w (p.symm (e (z 0)))) (by
      simp only [hp']
      exact isHolTo_precomp he.2.2.2 (f := fun z : Fin 1 → ℂ => z 0) (by fun_prop)))
  have hc : ∀ z, (e z).left = (u.ex fun _ => F (fun _ => 1) ⟨0, by omega⟩ * z).left ≫ ψ := fun z => by
    have e₁ : (fun _ => F (fun _ => 1) ⟨0, by omega⟩ * z) = F fun _ => z := by
      funext i
      rw [show (fun _ => z : Fin 1 → ℂ) = z • fun _ => 1 from funext fun _ => by simp, map_smul,
        show i = ⟨0, by omega⟩ from Fin.ext (by omega), Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e₁, hF, hp']
  refine ⟨_, fun h0 => ?_, hc⟩
  have h1 : ∀ z, e z = 1 := fun z => by
    have : e z = e 0 := Over.OverMorphism.ext (by simp only [hc, h0, zero_mul])
    rw [this]
    exact (he.2.2.1 0).2 ⟨0, 0, by simp⟩
  refine not_countable_complex ((Set.countable_range fun x : ℤ × ℤ => (x.1 : ℂ) + x.2 * omegaC H).mono fun z _ => ?_)
  obtain ⟨m, n, h⟩ := (he.2.2.1 z).1 (h1 z)
  exact ⟨(m, n), h.symm⟩
end GlobalTheory.CMSpreadCompare
