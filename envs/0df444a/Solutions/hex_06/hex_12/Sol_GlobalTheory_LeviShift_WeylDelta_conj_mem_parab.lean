-- Prove2me | solution 1 for GlobalTheory.LeviShift.WeylDelta.conj_mem_parab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:21.631081+00:00
-- url     : https://prove2.me/submissions/a33edcc8-ad77-4fb6-879c-5f20b707c3e8

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyUnipotentInvariant
import Definitions.hex_d1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylConjugateParabolicLogModulus
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_a2.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_8d.hex_6f.Thm_GlobalTheory_TruncKer_RadInv_act_rat_mem
import Theorems.hex_72.hex_09.Thm_GlobalTheory_TruncKer_RadInv_ratAct_inv_e_mem
import Theorems.hex_5c.hex_f1.Thm_GlobalTheory_TruncKer_WittFrame_sub_stdVec
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab diagH)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.LeviShift GlobalTheory.LeviShift.WeylDelta
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
namespace GlobalTheory.LeviShift.WeylDelta
theorem _root_.solution {π : Equiv.Perm (Fin (wittIndex V))} {ε : Fin (wittIndex V) → SignTypeˣ} {w : GF V}
    (hw : Φ.IsWeylRep D.sp.cm π ε w) (j : Fin (wittIndex V)) {m : GA D V}
    (hm : m ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.parab D.sp.cm V (AF D.host.F) (Φ.sub (invSV π ε (stdVec j)))) :
    rat V w * m * (rat V w)⁻¹ ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.parab D.sp.cm V (AF D.host.F) (Φ.sub (stdVec j)) := by
  have h1 : ∀ y ∈ Φ.sub (invSV π ε (stdVec j)), ratAct D.sp.cm V w y ∈ Φ.sub (stdVec j) := fun y hy => hw _ y hy
  have h2 : ∀ y ∈ Φ.sub (stdVec j), ratAct D.sp.cm V w⁻¹ y ∈ Φ.sub (invSV π ε (stdVec j)) := by
    intro y hy
    rw [Φ.sub_stdVec] at hy
    refine (Submodule.span_le (p := (Φ.sub (invSV π ε (stdVec j))).comap (ratAct D.sp.cm V w⁻¹))).2 ?_ hy
    rintro _ ⟨i, hi, rfl⟩
    exact RadInv.ratAct_inv_e_mem Φ hw (show i ≤ j from Nat.lt_succ_iff.1 hi)
  have hi : (rat V w)⁻¹ = rat V w⁻¹ := (map_inv _ _).symm
  have hm' : ∀ y, y ∈ (extSub (F := D.host.F) V (AF D.host.F) (Φ.sub (invSV π ε (stdVec j))) : Set _) ↔
      act D.sp.cm V m y ∈ (extSub (F := D.host.F) V (AF D.host.F) (Φ.sub (invSV π ε (stdVec j))) : Set _) := hm
  show ∀ y, y ∈ (extSub (F := D.host.F) V (AF D.host.F) (Φ.sub (stdVec j)) : Set _) ↔
      act D.sp.cm V (rat V w * m * (rat V w)⁻¹) y ∈ (extSub (F := D.host.F) V (AF D.host.F) (Φ.sub (stdVec j)) : Set _)
  intro y
  rw [GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul]
  constructor
  · intro hy
    have h3 : act D.sp.cm V (rat V w⁻¹) y ∈ extSub (F := D.host.F) V (AF D.host.F) (Φ.sub (invSV π ε (stdVec j))) :=
      RadInv.act_rat_mem h2 hy
    rw [← hi] at h3
    exact RadInv.act_rat_mem h1 ((hm' _).1 h3)
  · intro hy
    have h3 := RadInv.act_rat_mem h2 hy
    rw [← hi, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_inv] at h3
    have h4 := RadInv.act_rat_mem h1 ((hm' _).2 h3)
    have e : act D.sp.cm V (rat V w) (act D.sp.cm V (rat V w)⁻¹ y) = y := by
      rw [← GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul, mul_inv_cancel, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_one]
    rw [e] at h4
    exact h4
end GlobalTheory.LeviShift.WeylDelta
