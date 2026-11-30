-- Prove2me | solution 1 for GlobalTheory.TorsionForm.exists_sec_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:23.571588+00:00
-- url     : https://prove2.me/submissions/29434015-db79-4d4e-9161-9ded5d709083

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_3e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_MemVanishingIdealOfFormVanishingTorsion
import Theorems.hex_4d.hex_97.Thm_GlobalTheory_CommutatorPairing_val_const
import Theorems.hex_c3.hex_c3.Thm_GlobalTheory_EndOnTorsion_le_nonzeroLocus_iff
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_SectionRing_exists_sectionRing
import Theorems.hex_1f.hex_49.Thm_GlobalTheory_TorsionZero_aeval_mem_of_isHomogeneous
import Theorems.hex_b5.hex_46.Thm_GlobalTheory_TorsionZero_aeval_mul_of_isHomogeneous
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_TorsionZero_val_const
import Theorems.hex_38.hex_6c.Thm_GlobalTheory_WeilMul_val_const
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionForm
open TorsionZero
namespace GlobalTheory.TorsionForm
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp K) {L : LB X}
    (hL : L.IsLB) {N d : ℕ} {J : Type} (s : J → (lbPow L N).Sec) {F : MvPolynomial J K}
    (hF : F.IsHomogeneous d) :
    ∃ u : (lbPow L (N * d)).Sec, ∀ (z : Sp K ⟶ X) (v : J → K), z ≫ p = 𝟙 _ → Crd (lbPow L N) s z v →
      (⊤ ≤ z ⁻¹ᵁ Out.nonzeroLocus u ↔ MvPolynomial.eval v F ≠ 0) := by
  obtain ⟨R, _, _, _, 𝒜, _, Φ, -, -, -, hρ⟩ := SectionRing.exists_sectionRing K X p L hL
  have hm := aeval_mem_of_isHomogeneous 𝒜 (fun j => (Φ N (s j)).2) hF
  obtain ⟨u, hu⟩ := (Φ (N * d)).surjective ⟨_, hm⟩
  have hu' : (Φ _ u : R) = MvPolynomial.aeval (fun j => (Φ N (s j) : R)) F := congrArg Subtype.val hu
  refine ⟨u, ?_⟩
  rintro z v hz ⟨l, c, hl, hv⟩
  obtain ⟨ρ, hρc, hρ⟩ := hρ l
  let ev : R →ₐ[K] K :=
    { (TorsionZero.val z ((lbPow L 0).U l) hl).comp ρ with
      commutes' := fun a => (congrArg (TorsionZero.val z ((lbPow L 0).U l) hl) (hρc a)).trans
        (val_const p z hz _ hl a) }
  have e₁ : ev (Φ _ u) = TorsionZero.val z ((lbPow L (N * d)).U l) hl (u.f l) :=
    congrArg (TorsionZero.val z ((lbPow L 0).U l) hl) (hρ _ u)
  have e₂ : v = fun j => ev (Φ N (s j)) * c := funext fun j => by
    rw [hv, _root_.mul_comm, CrdCalc.valR_eq z _ hl]
    exact congrArg (· * (c : K)) (congrArg (TorsionZero.val z ((lbPow L 0).U l) hl) (hρ _ (s j))).symm
  rw [EndOnTorsion.le_nonzeroLocus_iff u z l hl, ← e₁, hu', MvPolynomial.comp_aeval_apply,
    ← MvPolynomial.coe_aeval_eq_eval]
  change _ ↔ MvPolynomial.aeval v F ≠ 0
  rw [e₂, aeval_mul_of_isHomogeneous _ _ hF, mul_ne_zero_iff]
  exact (and_iff_left (pow_ne_zero _ c.ne_zero)).symm
end GlobalTheory.TorsionForm
