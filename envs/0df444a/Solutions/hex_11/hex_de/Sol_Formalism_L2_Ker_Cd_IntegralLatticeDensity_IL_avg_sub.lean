-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL.avg_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:10.183963+00:00
-- url     : https://prove2.me/submissions/6a38fc54-0b2e-4c90-8a92-8a31e668575d

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_81.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopIso
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_9f.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopNorm
import Theorems.hex_2e.hex_bc.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_unionFd_fd
import Theorems.hex_f2.hex_d9.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_lint_unionFd
import Theorems.hex_cc.hex_27.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_vol_unionFd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions MeasureTheory
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open scoped Pointwise ENNReal Function
variable {D : Car} {N N' : ℕ}
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
theorem _root_.solution {M La : AddSubgroup (VC D N N')} [Countable La] [Countable M] (hle : M ≤ La)
    [Finite (La ⧸ M.addSubgroupOf La)] {s t : Set (VC D N N')}
    (hs : IsAddFundamentalDomain La s volume) (ht : IsAddFundamentalDomain M t volume)
    (f : VC D N N' → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfc : Continuous f)
    (hper : ∀ g ∈ La, ∀ x, f (x + g) = f x) :
    ⨍ x in t, f x = ⨍ x in s, f x := by
  haveI := Fintype.ofFinite (La ⧸ M.addSubgroupOf La)
  have hu := unionFd_fd hle hs
  have hperM : ∀ (g : M) (x : VC D N N'), f (g +ᵥ x) = f x := fun g x => by
    show f ((g : VC D N N') + x) = f x
    rw [add_comm]
    exact hper _ (hle g.2) x
  have hperL : ∀ (g : La) (x : VC D N N'), ENNReal.ofReal (f (g +ᵥ x)) = ENNReal.ofReal (f x) :=
    fun g x => by
      show ENNReal.ofReal (f ((g : VC D N N') + x)) = ENNReal.ofReal (f x)
      rw [add_comm, hper _ g.2 x]
  have hvol : volume t = volume (unionFd M La s) := ht.measure_eq hu
  have hint : ∫ x in t, f x = ∫ x in unionFd M La s, f x := ht.setIntegral_eq hu hperM
  have hlin : ∫⁻ x in unionFd M La s, ENNReal.ofReal (f x) =
      (Fintype.card (La ⧸ M.addSubgroupOf La) : ℝ≥0∞) * ∫⁻ x in s, ENNReal.ofReal (f x) :=
    lint_unionFd hs _ hperL
  have hI : ∀ u : Set (VC D N N'), ∫ x in u, f x = (∫⁻ x in u, ENNReal.ofReal (f x)).toReal :=
    fun u => MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hfc.aestronglyMeasurable
  have hn : (Fintype.card (La ⧸ M.addSubgroupOf La) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, hvol, vol_unionFd hs, hint, hI, hlin, hI,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul, mul_inv,
    show ∀ a b c : ℝ, a⁻¹ * b * (a * c) = (a⁻¹ * a) * b * c from fun a b c => by ring,
    inv_mul_cancel₀ hn, one_mul]
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
