-- Prove2me | solution 1 for GlobalTheory.TruncKer.RadInv.conj_mem_unipRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:43:47.130919+00:00
-- url     : https://prove2.me/submissions/8a884660-f403-4720-9791-c377626bae09

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyUnipotentInvariant
import Theorems.hex_8d.hex_6f.Thm_GlobalTheory_TruncKer_RadInv_act_rat_mem
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_a2.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab unipRad IsIsotropic diagH)
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.RadInv
variable {D : D7} {V : HSp D}
namespace GlobalTheory.TruncKer.RadInv
theorem _root_.solution {γ : GF V} {A B : Submodule D.host.E V.V}
    (h1 : ∀ x ∈ A, ratAct D.sp.cm V γ x ∈ B) (h2 : ∀ x ∈ B, ratAct D.sp.cm V γ⁻¹ x ∈ A)
    {n : GA D V} (hn : n ∈ unipRad D.sp.cm V (AF D.host.F) A) :
    rat V γ * n * (rat V γ)⁻¹ ∈ unipRad D.sp.cm V (AF D.host.F) B := by
  have hi : (rat V γ)⁻¹ = rat V γ⁻¹ := (map_inv _ _).symm
  have hc : ∀ y, act D.sp.cm V (rat V γ) (act D.sp.cm V (rat V γ⁻¹) y) = y := fun y => by
    rw [← GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul, ← map_mul, mul_inv_cancel, map_one, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_one]
  have hc' : ∀ y, act D.sp.cm V (rat V γ⁻¹) (act D.sp.cm V (rat V γ) y) = y := fun y => by
    rw [← GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul, ← map_mul, inv_mul_cancel, map_one, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_one]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [hi, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul, hn.1 _ (act_rat_mem h2 hy), hc]
  · have hz : act D.sp.cm V (rat V γ⁻¹) y ∈ extSub (F := D.host.F) V (AF D.host.F) (perp V A) :=
      (mem_extSub_perp D.sp.cm V).2 fun x hx => by
        have := (hR_act D.sp.cm V (rat V γ⁻¹) (act D.sp.cm V (rat V γ) x) y).trans
          ((mem_extSub_perp D.sp.cm V).1 hy _ (act_rat_mem h1 hx))
        rwa [hc'] at this
    have := act_rat_mem h1 (hn.2 _ hz)
    rw [GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_sub, hc] at this
    rwa [hi, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul, GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act_mul]
end GlobalTheory.TruncKer.RadInv
