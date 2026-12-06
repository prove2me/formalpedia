-- Prove2me | solution 1 for GlobalTheory.HeckeVacuum.om_elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:47:21.346528+00:00
-- url     : https://prove2.me/submissions/3f227c0f-c9ad-431c-949a-5e63e587dd88

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_HeckeVacuum_inv_act_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e3.hex_19.Thm_GlobalTheory_SplitDetCharacter_char_eq_of_mul_conj
import Theorems.hex_97.hex_be.Thm_GlobalTheory_SplitHecke_suppAt_one
import Theorems.hex_02.hex_e6.Thm_GlobalTheory_SplitLinear_det_conj
import Theorems.hex_1b.hex_34.Thm_GlobalTheory_SplitLinear_om_eq_sum_lattice
import Theorems.hex_18.hex_f4.Thm_GlobalTheory_SplitLinear_suppAt_one
import Theorems.hex_ac.hex_b2.Thm_GlobalTheory_SplitPlace_suppAt_conj
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_59.hex_70.Thm_GlobalTheory_WeilUniq_suppAt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {e : AE D} {P : Pl D.host.E} {ϖ : 𝓞 D.host.E} {k : ℕ} {α : GA D T}
variable {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {f : WO S T → ℂ}
namespace GlobalTheory.HeckeVacuum
theorem _root_.solution (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hL : (ΛT : Set _) = L0c D T) (he : IsSplitIdem D e) (hα : IsHeckeElt T e (ϖ : D.host.E) k α)
    (hf : IsThetaFunO ψ S T f) (hv : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f)
    {Δ : Finset (WO S T)} (hΔ : IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) α Δ) :
    om (1, α) f = ((χS (GlobalTheory.VecInv.detAt e he.1 T α) : ℂ) * ((Real.sqrt (Δ.card : ℝ) : ℝ) : ℂ)⁻¹) •
      ∑ u ∈ Δ, heisO ψ S T u f := by
  have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
  have hle : ∀ w ∈ latO S T ΛS ΛT (fun _ => True), IsHalf (cA D e) w →
      actO S T 1⁻¹ α⁻¹ w ∈ latO S T ΛS ΛT (fun _ => True) := by
    rw [hL, inv_one]; exact inv_act_mem he hα
  rw [GlobalTheory.SplitLinear.om_eq_sum_lattice hW hS hT he' hf
    (fun u hu hh => hh.elim (hv.2 _ he' u hu) (hv.2 _ (GlobalTheory.SplitScalar.isSplitIdem_conj he') u hu))
    (GlobalTheory.SplitLinear.suppAt_one _ S) (GlobalTheory.SplitPlace.suppAt_conj hα.2.1) (GlobalTheory.VecInv.isDetAt_detAt _ he'.1 S 1)
    (GlobalTheory.VecInv.isDetAt_detAt _ he'.1 T α) (R := Δ) (by rw [inv_one]; exact hΔ.1)
    (by rw [inv_one]; exact fun w hw _ => hΔ.2 w hw) hle, splitFacO, map_one, map_one, inv_one, one_mul,
    GlobalTheory.SplitDetCharacter.char_eq_of_mul_conj hW.resS _ _
      (GlobalTheory.SplitLinear.det_conj he'.1 (GlobalTheory.VecInv.isDetAt_detAt _ he.1 T α))]
end GlobalTheory.HeckeVacuum
