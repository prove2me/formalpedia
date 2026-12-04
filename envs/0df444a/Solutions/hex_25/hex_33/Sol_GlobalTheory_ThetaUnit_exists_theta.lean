-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:16.60923+00:00
-- url     : https://prove2.me/submissions/f386f526-6e2c-4e49-8a05-e37ecb454ec6

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_f2.hex_87.Thm_GlobalTheory_ThetaUnit_secIsMul_iff
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_ThetaUnit_exists_integral_term
import Theorems.hex_07.hex_eb.Thm_GlobalTheory_ThetaUnit_exists_expandsAt_of_integral
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_ThetaUnit_nonzeroOnSpecial_of_mem
import Theorems.hex_e8.hex_d9.Thm_GlobalTheory_ThetaUnit_isUnit_of_nonzeroOnSpecial
import Theorems.hex_6e.hex_51.Thm_GlobalTheory_ThetaUnit_secScal_one_iff
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_ThetaUnit_exists_eq_smul
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_ThetaUnit_exists_mem_nonzeroLocus
import Theorems.hex_61.hex_26.Thm_GlobalTheory_ThetaUnit_eq_one_of_weight_zero
import Theorems.hex_85.hex_ea.Thm_GlobalTheory_ThetaUnit_exists_eq_smul_group
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_ConstFam_resF_injective
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_FamFree_exists_fam_single
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_c4.hex_2e.Thm_P2M_GlobalTheory_IndivisibleSection_cst_mul__48f436d796ba
import Theorems.hex_e9.hex_54.Thm_P2M_GlobalTheory_IndivisibleSection_cst_one__21ea7f0379b8
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_regular
import Theorems.hex_49.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_sub
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ThetaUnit
theorem _root_.solution (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) [GeometricallyConnected G.hom] (th : D.toPre.SecB 1 0)
    (hth : ∃ x, D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus th) :
    ∃ (σ : H0 U.LG.L 1) (fam : ∀ α, D.toPre.SecB 1 α), fam 0 = th ∧ (∀ n, U.toUnifPre.ExpandsAt n 1 σ fam) ∧
      (∀ α, α ≠ 0 → ∃ a ∈ I, ∃ g : D.toPre.SecB 1 α, SecIsMul D.toPre.P.A.hom a (fam α) g) ∧
      (∀ (σ' : H0 U.LG.L 1) (fam' : ∀ α, D.toPre.SecB 1 α), fam' 0 = th →
        (∀ n, U.toUnifPre.ExpandsAt n 1 σ' fam') → σ' = σ) ∧
      (∀ s : H0 U.LG.L 1, ∃! b : R, SecIsMul G.hom b s σ) ∧
      ∀ (s : H0 U.LG.L 1) (b : R), SecIsMul G.hom b s σ → (IsUnit b ↔ NonzeroOnSpecial U s) ∧
        (IsUnit b ↔ ∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus s) := by
  obtain ⟨Φ, hΦ, -⟩ := FamFree.exists_fam_single (F := FractionRing R) hG D.tau_bimult le_rfl 0
    (resF D.toPre (FractionRing R) 1 0 th)
  have h₀ := (secScal_one_iff D.toPre Φ 0 th).2 hΦ.symm
  have ex : ∀ α, ∃ g : D.toPre.SecB 1 α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α)
      (DegPre.famε 1) (Φ.s α) (D.toPre.famφB α) (DegPre.famε 1) g (DegPre.prB D.toPre (FractionRing R)).left 1 ∧
      (α ≠ 0 → ∃ a ∈ I, ∃ g' : D.toPre.SecB 1 α, SecIsMul D.toPre.P.A.hom a g g') := fun α => by
    by_cases hα : α = 0
    · subst hα
      exact ⟨th, h₀, fun h => absurd rfl h⟩
    · obtain ⟨a, ha, g, g', h₁, h₂⟩ := exists_integral_term hG D Φ th h₀ α hα
      exact ⟨g, h₂, fun _ => ⟨a, ha, g', h₁⟩⟩
  choose fam hfam hmem using ex
  have hres : ∀ α, resF D.toPre (FractionRing R) 1 α (fam α) = famComp D.toPre (FractionRing R) 1 α Φ :=
    fun α => (secScal_one_iff D.toPre Φ α _).1 (hfam α)
  obtain rfl : fam 0 = th := resF_injective D.toPre (FractionRing R) 1 0 ((hres 0).trans hΦ)
  obtain ⟨σ, hσ⟩ := exists_expandsAt_of_integral hI U le_rfl Φ fam hfam
  have hgen := exists_eq_smul_group hG hI U hσ hres (exists_eq_smul hS D.toPre _ hth)
  obtain ⟨g, hg, hn⟩ := exists_mem_nonzeroLocus hI U.toUnifPre (hσ 0) hth hmem
  obtain ⟨J, hJ⟩ := exists_good' U.LG.isLB g
  have hu := isUnit_sval σ (𝟙 _) g hn hJ
  have := U.smooth
  refine ⟨σ, fam, rfl, hσ, hmem, fun σ' fam' h hE => ?_, fun s => ?_, fun s b hb => ?_⟩
  · obtain ⟨b, hb⟩ := hgen σ'
    obtain rfl := eq_one_of_weight_zero hI U.toUnifPre hσ hE h hth hb
    exact hb.trans (one_smul R _)
  · obtain ⟨b, hb⟩ := hgen s
    have hb' := (secIsMul_iff _ _ _ _).2 hb
    refine ⟨b, hb', fun b' h => by_contra fun hne => hu.ne_zero (cst_regular G.hom g (sub_ne_zero.2 hne) ?_)⟩
    have e := (sval_of_secIsMul h (𝟙 _) g hJ).symm.trans (sval_of_secIsMul hb' _ g hJ)
    rw [Category.id_comp] at e
    show _ * _ = _ * _
    rw [cst_sub, sub_mul, e, sub_self, mul_zero]
  · have h₁ : IsUnit b → ∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus s := fun h => by
      refine ⟨g, hg, (SectionBaseChange.mem_nonzeroLocus s _).2 ⟨_, hJ.mem _ (𝟙 _), ?_⟩⟩
      obtain ⟨u, rfl⟩ := h
      have e := sval_of_secIsMul hb (𝟙 _) g hJ
      have hc : IsUnit (cst (𝟙 _ ≫ G.hom) g u.val) :=
        IsUnit.of_mul_eq_one (cst (𝟙 _ ≫ G.hom) g u⁻¹.val) (by rw [← cst_mul', u.mul_inv, cst_one'])
      exact (e ▸ hc.mul hu : IsUnit (sval s _ g J))
    have h₂ : (∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus s) → NonzeroOnSpecial U s :=
      fun ⟨g, h, h'⟩ => nonzeroOnSpecial_of_mem U s g h h'
    exact ⟨⟨h₂ ∘ h₁, isUnit_of_nonzeroOnSpecial U hb⟩, h₁, isUnit_of_nonzeroOnSpecial U hb ∘ h₂⟩
end GlobalTheory.ThetaUnit
