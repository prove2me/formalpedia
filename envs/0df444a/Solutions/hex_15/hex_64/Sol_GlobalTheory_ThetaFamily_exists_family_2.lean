-- Prove2me | solution 2 for GlobalTheory.ThetaFamily.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:49.733879+00:00
-- url     : https://prove2.me/submissions/fba3ba07-3dad-4e9b-8988-edac081c52d7

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_e2.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusFrame
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_b1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupBoundsLeGeneratorConstantMulSizeStatement
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsReducedIntegralBasisHarmonicPolynomialsStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevelStatement
import Definitions.hex_be.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRulesLinearAndLevelCongruenceStatement
import Definitions.hex_67.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogSupNormThetaGeneratorLeStatement
import Definitions.hex_a1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortFiniteGeneratorsThetaLattice
import Theorems.hex_7e.hex_ec.Thm_Formalism_L2_Pj_existsUnique_thRule
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_6d.hex_67.Thm_GlobalTheory_T_theta_rules_linear_and_level_congruence
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFamily
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.ThetaFamily
theorem _root_.solution (hci : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2) {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
    (nab : NabV Xo c) (hn : IsNab Xo c nab) (ht : ThValTot Xo c nab) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) {R : ℕ}
    (b : Fin R → MvPolynomial (LtN Dw n) c.F) (hb : ∀ i, b i ∈ harmA (Dw := Dw) c a n)
    (hgen : ∀ P ∈ harmA (Dw := Dw) c a n, ∃ z : Fin R → ℤ, P = ∑ i, (z i : c.F) • b i) :
    ∃ g : (Fin n → LevQ Dw l) × Fin R → Rul Xo c,
      (∀ p, IsThRule Xo c nab (fun k => levRep (p.1 k)) (b p.2) (g p)) ∧
      ∀ f ∈ thGen Xo c nab a n, f ∈ AddSubgroup.closure (Set.range g) := by
  have hex : ∀ p : (Fin n → LevQ Dw l) × Fin R,
      ∃ f : Rul Xo c, IsThRule Xo c nab (fun k => levRep (p.1 k)) (b p.2) f := fun p =>
    (existsUnique_thRule Xo c nab ht (fun k => levRep (p.1 k)) (hb p.2)).exists
  choose g hg using hex
  refine ⟨g, hg, ?_⟩
  rintro f ⟨x, P, hP, hf⟩
  obtain ⟨hlin, hmod⟩ := GlobalTheory.T.theta_rules_linear_and_level_congruence hci E H Dw l Xo c nab hn a n
  set q : Fin n → LevQ Dw l := fun k => Submodule.Quotient.mk (x k) with hq
  have hrep : ∀ k, x k - levRep (q k) ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La) := by
    intro k
    have h1 : Submodule.Quotient.mk (levRep (q k)) = q k := by
      unfold levRep
      exact Classical.choose_spec (Submodule.Quotient.mk_surjective _ (q k))
    rw [← Submodule.Quotient.eq, h1]
  have hf' : IsThRule Xo c nab (fun k => levRep (q k)) P f := hmod x _ P f hrep hf
  obtain ⟨z, hz⟩ := hgen P hP
  have hsum : f = ∑ i, ((z i : ℤ) : c.F) • g (q, i) := by
    refine hlin (fun k => levRep (q k)) R (fun i => ((z i : ℤ) : c.F)) b f (fun i => g (q, i)) hb ?_ ?_ ?_
    · rw [← hz]; exact hP
    · rw [← hz]; exact hf'
    · intro i; exact hg (q, i)
  rw [hsum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self (q, i))) _
end GlobalTheory.ThetaFamily
