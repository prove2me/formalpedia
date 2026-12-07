-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.ExRat.fnOf_mul_r_mul_fnAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:30.645145+00:00
-- url     : https://prove2.me/submissions/f0029c5f-2165-441f-92bf-8d70b8b60e3e

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_0b.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianO1PullbackFubiniStudyMetric
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_c0.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExists
import Theorems.hex_0d.hex_6a.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_yc_ne_zero
import Theorems.hex_fa.hex_7b.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_fnAt_change
import Theorems.hex_75.hex_fb.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_rule_frame
import Theorems.hex_0e.hex_23.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_rule_chart
import Theorems.hex_b6.hex_ab.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_rat_rule
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ExRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ MP ℤ m n)
variable {M : HermLB (mpStr ℤ m n)} {A : HermLine (Bk n)}
  {u : ∀ (b : M.B.ι) (c : ∀ k, Bk n k), Γ(MP ℤ m n, M.B.U b ⊓ mchart c)ˣ}
namespace GlobalTheory.CompanionTheory.MixZ.ExRat
theorem _root_.solution (hu : RepBy M A u) {r : (M.restr i).B.ι → X.functionFieldˣ} (hr : IsRatSec (M.restr i).B r)
    {f g : Pol n} {α β : Fin (m + 1) → ℕ} (hf : IsMultiHomog f α) (hg : IsMultiHomog g β)
    (hd : ∀ k, (α k : ℤ) - β k = A.a k) (b : M.B.ι) (c : ∀ k, Bk n k)
    (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c) (hb : genericPoint X ∈ i ⁻¹ᵁ (M.B.U b ⊓ mchart c))
    (e : fnI i _ hb (u b c).val * (r (fun _ => b) : X.functionField) * fnAt i c hc g = fnAt i c hc f)
    (b' : M.B.ι) (c' : ∀ k, Bk n k) (hc' : genericPoint X ∈ i ⁻¹ᵁ mchart c')
    (hb' : genericPoint X ∈ i ⁻¹ᵁ (M.B.U b' ⊓ mchart c')) :
    fnOf _ hb' (i.app _ (u b' c').val) * (r (fun _ => b') : X.functionField) * fnAt i c' hc' g = fnAt i c' hc' f := by
  have hbc : genericPoint X ∈ i ⁻¹ᵁ (M.B.U b' ⊓ mchart c) := ⟨hb'.1, hc⟩
  have s1 : fnI i _ hbc (u b' c).val * (r (fun _ => b') : X.functionField) =
      fnI i _ hb (u b c).val * (r (fun _ => b) : X.functionField) := by
    rw [rule_frame i hu b b' c hb hbc, rat_rule i hr b b' hb.1 hb'.1]
    ring
  have s2 := rule_chart i hu b' c c' hbc hb' hc
  rw [← s1, s2, fnAt_change i c c' hc hc' hg, fnAt_change i c c' hc hc' hf] at e
  have hPQ : (∏ k, yc i c hc ⟨k, c' k⟩ ^ α k) =
      (∏ k, yc i c hc ⟨k, c' k⟩ ^ A.a k) * ∏ k, yc i c hc ⟨k, c' k⟩ ^ β k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : (α k : ℤ) = A.a k + β k := by
      have := hd k
      omega
    rw [← zpow_natCast (yc i c hc ⟨k, c' k⟩) (α k), h1, zpow_add₀ (yc_ne_zero i c c' hc hc' k), zpow_natCast]
  have hne : (∏ k, yc i c hc ⟨k, c' k⟩ ^ A.a k) * ∏ k, yc i c hc ⟨k, c' k⟩ ^ β k ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (yc_ne_zero i c c' hc hc' k))
      (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (yc_ne_zero i c c' hc hc' k))
  apply mul_left_cancel₀ hne
  have e' : fnI i _ hb' (u b' c').val = fnOf _ hb' (i.app _ (u b' c').val) := rfl
  rw [e'] at e
  linear_combination e + fnAt i c' hc' f * hPQ
end GlobalTheory.CompanionTheory.MixZ.ExRat
