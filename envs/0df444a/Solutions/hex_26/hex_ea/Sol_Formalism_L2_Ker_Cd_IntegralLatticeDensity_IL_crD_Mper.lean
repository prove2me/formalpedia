-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL.crD_Mper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:37:17.03501+00:00
-- url     : https://prove2.me/submissions/9b161b52-c7d3-4361-9c35-75e1b1cb4b69

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_81.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopIso
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_9f.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopNorm
import Theorems.hex_f5.hex_83.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_crD_shift
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_ep_mul_conj
import Theorems.hex_bd.hex_51.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_IL_ep_eq_one_iff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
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
open NumberField Formalism.BasicNotions MeasureTheory Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
open scoped Pointwise ENNReal Function
variable {D : Car} {N N' : ℕ}
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
theorem _root_.solution (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')} {G : VC D N N' → ℂ}
    (hG : G ∈ ThSp D T La₁) (hZ : ∀ x ∈ La₂, ∀ y ∈ La₂, ∃ b : ℤ, (Hf D T x y).im = b)
    {x x' : VC D N N'} (hx : x ∈ La₂) (hx' : x' ∈ La₂) :
    ∀ m ∈ La₁ ⊓ La₂, ∀ z, crD T (trm T G x) (trm T G x') (z + m) =
      crD T (trm T G x) (trm T G x') z := by
  intro m hm z
  have hm' := AddSubgroup.mem_inf.mp hm
  rw [crD_shift T hG hm'.1 x x' z, ep_mul_conj]
  obtain ⟨b, hb⟩ := hZ (x - x') (La₂.sub_mem hx hx') m hm'.2
  rw [(ep_eq_one_iff _).2 ⟨b, hb⟩, one_mul]
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.IL
