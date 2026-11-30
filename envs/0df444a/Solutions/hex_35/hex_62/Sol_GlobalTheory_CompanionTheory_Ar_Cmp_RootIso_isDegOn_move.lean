-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.isDegOn_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:22:16.369082+00:00
-- url     : https://prove2.me/submissions/4a5a1978-4ef7-4edc-878d-6e6a426bb298

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeLatticeQuotientFormsStatement
import Definitions.hex_64.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagVectorBundleTransportStatement
import Definitions.hex_be.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLinesStatement
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Theorems.hex_31.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_specializes_iso
import Theorems.hex_0e.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_regAt_eq
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_inChart_iff
import Theorems.hex_6c.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_span_eq_iff
import Theorems.hex_52.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_isGenAt_move
import Theorems.hex_07.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_CoordInhab_inChart_iff
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_a6.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flag_tens_gen
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {ξ' : Spec (CommRingCat.of Ω) ⟶ X'}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
theorem _root_.solution (e : X' ≅ X) (hξ : ξ' ≫ e.hom = ξ) {Λ : Lat ξ Ω} {Λ' : Lat ξ' Ω} {μ : Ω} (hμ : μ ≠ 0)
    (hgen : ∀ q, ∃ t, Λ'.IsGenAt q t)
    (hmem : ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1) (x : Ω), x ∈ Λ' q ↔ μ * x ∈ Λ ⟨e.hom q.1, h⟩) (n : ℤ)
    {K : Type} [Fintype K] {ι : K → Type} {y : (Σ k, ι k) → Ω} {a : K → ℤ} {c₀ : Ω}
    (hD : (Lat.tens (fun _ : Unit => Λ') fun _ => n).IsDegOn Set.univ y a c₀) :
    (Lat.tens (fun _ : Unit => Λ) fun _ => n).IsDegOn Set.univ y a (μ ^ n * c₀) := by
  refine ⟨mul_ne_zero (zpow_ne_zero _ hμ) hD.1, fun p _ c hc => ?_⟩
  obtain ⟨q, h, rfl⟩ : ∃ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1), p = ⟨e.hom q.1, h⟩ := by
    have hq : genPt ξ' ⤳ e.inv p.1 := by
      apply specializes_iso e
      have : e.hom (e.inv p.1) = p.1 := by simp
      rw [this]
      subst hξ
      exact p.2
    refine ⟨⟨e.inv p.1, hq⟩, ?_, ?_⟩
    · have : e.hom (e.inv p.1) = p.1 := by simp
      show genPt ξ ⤳ e.hom (e.inv p.1)
      rw [this]
      exact p.2
    · exact Subtype.ext (by simp)
  have hc' := (inChart_iff e hξ q h _ c).1 hc
  obtain ⟨t, ht⟩ := hgen q
  have g' := Flag.tens_gen (fun _ : Unit => Λ') (fun _ => n) q (fun _ => t) fun _ => ht
  have g := Flag.tens_gen (fun _ : Unit => Λ) (fun _ => n) ⟨e.hom q.1, h⟩ (fun _ => μ * t) fun _ =>
    isGenAt_move e hξ hμ (hmem q h) ht
  have d := hD.2 q trivial c hc'
  rw [g'.2] at d
  rw [g.2]
  simp only [Finset.univ_unique, Finset.prod_singleton] at d ⊢
  have hP : (∏ k, y ⟨k, c k⟩ ^ a k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ fun hk => hc.1 ?_
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  set P := ∏ k, y ⟨k, c k⟩ ^ a k with hPdef
  have ht0 := ht.1
  have hc0 := hD.1
  have hm0 : μ ^ n ≠ 0 := zpow_ne_zero _ hμ
  have htn : t ^ n ≠ 0 := zpow_ne_zero _ ht0
  rw [smul_eq_mul] at d
  rw [smul_eq_mul]
  obtain ⟨d1, d2⟩ := (span_eq_iff htn (mul_ne_zero hP hc0)).1 d
  rw [regAt_eq e hξ q h] at d1 d2
  rw [mul_zpow]
  refine (span_eq_iff (mul_ne_zero hm0 htn) (mul_ne_zero hP (mul_ne_zero hm0 hc0))).2 ⟨?_, ?_⟩
  · convert d1 using 1
    field_simp
  · convert d2 using 1
    field_simp
end GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
