-- Prove2me | solution 1 for Formalism.L2.DIV.bi_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:11:15.111255+00:00
-- url     : https://prove2.me/submissions/c9579dbe-3b1d-4f2f-9ffb-8a13a8bc6da5

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_8d.hex_ea.Thm_Formalism_BranchingDeterminantCap_boundsIVal
import Theorems.hex_88.hex_b5.Thm_Formalism_DivisionValues_boundsIVal
import Theorems.hex_19.hex_f2.Thm_Formalism_L2_DIV_BlockDat_HV_pos
import Theorems.hex_7b.hex_2f.Thm_Formalism_L2_DIV_BlockDat_HV_rat
import Theorems.hex_53.hex_65.Thm_Formalism_L2_DIV_BlockDat_Pq_surj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {Bs : DefBase K} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {N : IndefNum Bs}
namespace Formalism.L2.DIV
theorem _root_.solution [IsTotallyComplex K] {Df : DefSide Bs} (wf : Df.WF) (t : Bs.Tup) {n' : ℕ}
    (H' : Matrix (Fin n') (Fin n') K) (hH : H'ᴴ = H') (hH' : IsUnit H'.det)
    (E : Matrix (Fin n') (Fin (Df.nV t)) K) (Pr : Matrix (Fin (Df.nV t)) (Fin n') K) (hE : IsOrthProj H' E Pr)
    (hHV : Df.HV t = Eᴴ * H' * E) (A B : Submodule (𝓞 K) (Fin n' → K)) (hA : Submodule.IsLattice K A)
    (hMt : Df.Mt t = cutLat E A) (s : ℕ) (hs : 0 < s) (hsA : ∀ x ∈ Formalism.HermitianLatticesTheory.dual (hform H') A, (s : 𝓞 K) • x ∈ B)
    (G : ℕ) (hG : 0 < G) (hGB : ∀ x ∈ B, (G : 𝓞 K) • (E * Pr).mulVec x ∈ A)
    (eb : ∀ t, HeightOneSpectrum (𝓞 K) → Fin (Df.dQ t) → Fin (Df.dQ t) → K) (y : HeightOneSpectrum (𝓞 K))
    (heb : IsLocBasis (Df.abelian₂ t) y (eb t y)) :
    (vw y (Df.Gm eb t y) : ℝ) ≤ (Df.dQ t : ℝ) * ((vw y (G : K) : ℝ) + (vw y (s : K) : ℝ)) := by
  have h := boundsIVal K Bs.K0 wf.cm Bs.v0 wf.conj n' (Df.nV t) (Df.dQ t) H' hH hH' E Pr hE
    (fun i j => hHV ▸ wf.HV_rat t i j) (fun v => hHV ▸ wf.HV_pos t v) (Df.Pq t) (wf.Pq_surj t) A B hA s hs hsA G hG hGB y
    (eb t y) (by rw [← hMt]; exact heb)
  rw [← hHV] at h
  have h' : vw y (Df.Gm eb t y) ≤ (Df.dQ t : ℤ) * (vw y (G : K) + vw y (s : K)) := h
  exact_mod_cast h'
end Formalism.L2.DIV
