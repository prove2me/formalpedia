-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.Main.poincareLelong_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:35.078765+00:00
-- url     : https://prove2.me/submissions/54fd9d66-cb93-45f3-903a-8c6b8fdc7b1f

import Mathlib
import Definitions.hex_f2.hex_46.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelongInv_3a954af13e624f25
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_f8.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegrableOfResolutionStatement
import Definitions.hex_0c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ResolutionExistsOfResolutionStatementStatement
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_d0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FinitePrimesSumSquaresZeroStatement
import Definitions.hex_16.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrimeStatement
import Definitions.hex_44.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RingKrullDimTwistSuccStatement
import Definitions.hex_47.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsMultiHomogIdealStatement
import Definitions.hex_22.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultAtTwistQuadEqStatement
import Definitions.hex_5a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HorizontalDivSuppTwistStatement
import Definitions.hex_b2.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwLineSmoothConjInvariantGlueStatement
import Definitions.hex_7d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralConjLineEqStatement
import Definitions.hex_d1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FibreTwistEqUnionEmbeddingsStatement
import Definitions.hex_b6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecompositionStatement
import Definitions.hex_c0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PoincareLelongOfInv
import Theorems.hex_ce.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_exists_prime_noRoot
import Theorems.hex_23.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_isArithVar_twist
import Theorems.hex_e6.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_isSectionOn_twist
import Theorems.hex_2b.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_twist_double
import Theorems.hex_c3.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_pot_cons
import Theorems.hex_c1.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_tw_cons
import Theorems.hex_a1.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_logNorm_inv_one
import Theorems.hex_58.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_logNorm_tw_inv_one
import Theorems.hex_b5.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_isSectionOn_inv_one
import Theorems.hex_f4.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_isSmooth_inv
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_tw_cons_smooth
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_4c.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ptsIntegrable_of_resK
import Theorems.hex_d3.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Tw_twist_injective
import Theorems.hex_2e.hex_8b.Thm_GlobalTheory_T_horizontal_divSupp_twist_eq_image
import Theorems.hex_90.hex_42.Thm_GlobalTheory_T_multAt_twist_quad_eq
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_T_resolution_exists_of_resolution_statement
import Theorems.hex_48.hex_8d.Thm_GlobalTheory_T_twLine_smooth_conjInvariant_glue
import Theorems.hex_05.hex_e8.Thm_GlobalTheory_T_twist_isPrime_of_isPrime_of_noRoot
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_inv_one
import Theorems.hex_fc.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_inv_one
import Theorems.hex_5d.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ptsIndep_of
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.Main
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
namespace GlobalTheory.CompanionTheory.Ar.Tw.Main
theorem _root_.solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → GlobalTheory.CompanionTheory.Hypotheses₂.PoincareLelongInv →
      GlobalTheory.CompanionTheory.Ar.Pub.PoincareLelong := by
  intro hRK hInv K _ ι _ P n L A B s hP hL hA hB hBa hs
  classical
  have hI : PtsIntegrableStatement := GlobalTheory.CompanionTheory.Ar.Giv.ptsIntegrable_of_resK hRK
  have hD : PtsIndepStatement := ptsIndep_of (GlobalTheory.T.resolution_exists_of_resolution_statement hRK) resBridge
  have hPp : P.IsPrime := hP.2.1.1
  set H : Set (Ideal (MRing ι)) := {W | W ∈ divSupp P s ∧ IsHorizontal W} with hH
  have hHfin : H.Finite := (divSupp_finite P s).subset fun W h => h.1
  have hHar : ∀ W ∈ H, IsArithVar W (n + 1) := fun W h =>
    (divSuppArith K ι P (n + 1) A s W hP hs h.1).1 h.2
  obtain ⟨p, hp, hpS⟩ := exists_prime_noRoot (insert P H) (hHfin.insert P) (by
    rintro W (rfl | hW)
    · exact ⟨hPp, hP.2.2.1⟩
    · exact ⟨(hHar W hW).2.1.1, hW.2⟩)
  have hp0 : p ≠ 0 := hp.ne_zero
  have hRP : NoRoot p P := hpS P (Set.mem_insert _ _)
  have hRW : ∀ W ∈ H, NoRoot p W := fun W h => hpS W (Set.mem_insert_of_mem _ h)
  have hF := fun C : HermLine ι => GlobalTheory.T.twLine_smooth_conjInvariant_glue K ι p C hp0
  have hP' : IsArithVar (twist p P) (n + 2) := isArithVar_twist hP hRP
  have hInv' := hInv (Option K) (Tb ι) (twist p P) n (fun j => twLine p (L j)) (twLine p A) (twLine p B)
    (inc s) hP' (fun j => (hF _).1 (hL j)) ((hF _).1 hA) ((hF _).1 hB)
    (fun j => (hF _).2.2.1) (hF _).2.2.1 (hF _).2.2.1
    (by funext o; cases o with
        | none => rfl
        | some k => exact congrFun hBa k)
    (isSectionOn_twist hs)

  have e1 := twist_double hI hD hp0 (e := n + 1) (L := Fin.cons B L) (A := A) (s := s) hP hRP
    (tw_cons_smooth hB hL) hA hs
  rw [tw_cons, pot_cons, pot_cons] at e1
  have e3 := twist_double hI hD hp0 (e := n + 1) (L := Fin.cons A L) (A := invLine B) (s := 1) hP hRP
    (tw_cons_smooth hA hL) (isSmooth_inv hB) (isSectionOn_inv_one hPp.ne_top hBa)
  rw [tw_cons, pot_cons, pot_cons, logNorm_inv_one, logNorm_tw_inv_one] at e3
  have e2 : ∀ W ∈ H, ptsIntegral (twist p W) (pot fun j => twLine p (L j))
      (fun z => Real.log ((twLine p B).h z)) = 2 * ptsIntegral W (pot L) (fun z => Real.log (B.h z)) := by
    intro W hW
    have hWa := hHar W hW
    have := twist_double hI hD hp0 (e := n) (L := L) (A := invLine B) (s := 1) hWa (hRW W hW) hL
      (isSmooth_inv hB) (isSectionOn_inv_one hWa.2.1.1.ne_top hBa)
    rwa [logNorm_inv_one, logNorm_tw_inv_one] at this
  have hsup : twist p P ⊔ Ideal.span {inc s} =
      (P ⊔ Ideal.span {s}).map inc ⊔ Ideal.span {quad p} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, twist, sup_right_comm]
  have hdiv := GlobalTheory.T.horizontal_divSupp_twist_eq_image K ι p P s (fun W hW hh =>
    GlobalTheory.T.twist_isPrime_of_isPrime_of_noRoot K ι p W (hHar W ⟨hW, hh⟩).2.1.1 (hRW W ⟨hW, hh⟩))
  have hsum : (∑ᶠ (W') (_ : W' ∈ divSupp (twist p P) (inc s) ∧ IsHorizontal W'),
        (multAt (twist p P ⊔ Ideal.span {inc s}) W' : ℝ) *
          ptsIntegral W' (pot fun j => twLine p (L j)) (fun z => Real.log ((twLine p B).h z))) =
      2 * ∑ᶠ (W) (_ : W ∈ divSupp P s ∧ IsHorizontal W),
        (multAt (P ⊔ Ideal.span {s}) W : ℝ) * ptsIntegral W (pot L) (fun z => Real.log (B.h z)) := by
    have h1 : (∑ᶠ (W') (_ : W' ∈ divSupp (twist p P) (inc s) ∧ IsHorizontal W'),
        (multAt (twist p P ⊔ Ideal.span {inc s}) W' : ℝ) *
          ptsIntegral W' (pot fun j => twLine p (L j)) (fun z => Real.log ((twLine p B).h z))) =
        ∑ᶠ W' ∈ {W' | W' ∈ divSupp (twist p P) (inc s) ∧ IsHorizontal W'},
        (multAt (twist p P ⊔ Ideal.span {inc s}) W' : ℝ) *
          ptsIntegral W' (pot fun j => twLine p (L j)) (fun z => Real.log ((twLine p B).h z)) := rfl
    have h2 : (∑ᶠ (W) (_ : W ∈ divSupp P s ∧ IsHorizontal W),
        (multAt (P ⊔ Ideal.span {s}) W : ℝ) * ptsIntegral W (pot L) (fun z => Real.log (B.h z))) =
        ∑ᶠ W ∈ H, (multAt (P ⊔ Ideal.span {s}) W : ℝ) * ptsIntegral W (pot L) (fun z => Real.log (B.h z)) := rfl
    rw [h1, h2, hdiv, finsum_mem_image (twist_injective p).injOn, mul_finsum_mem]
    refine finsum_mem_congr rfl fun W hW => ?_
    rw [e2 W hW, hsup, GlobalTheory.T.multAt_twist_quad_eq K ι p _ W hW.1.1 (GlobalTheory.T.twist_isPrime_of_isPrime_of_noRoot K ι p W (hHar W hW).2.1.1 (hRW W hW))]
    ring
  have hInv2 : ptsIntegral (twist p P)
      (Fin.cons (fun z => Real.log ((twLine p B).h z)) (pot fun j => twLine p (L j)))
      (logNorm (twLine p A) (inc s)) = _ := hInv'
  rw [e1, hsum, e3] at hInv2
  linarith
end GlobalTheory.CompanionTheory.Ar.Tw.Main
