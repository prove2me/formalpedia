-- Prove2me | solution 1 for GlobalTheory.FockDegPf.atPl_heisOp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:46:38.888716+00:00
-- url     : https://prove2.me/submissions/d64d7ae2-f3d9-445d-ac7c-993b27944174

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplicationStatement
import Definitions.hex_bb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExists
import Theorems.hex_64.hex_ef.Thm_GlobalTheory_FockDegPf_heisOp_totalDegree_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_KFixIrr_tprod_mem_degLE
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_RealLift_PolRangePf_atPl_tprod
import Theorems.hex_de.hex_ba.Thm_GlobalTheory_RealLift_atPl_tprod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH
open scoped Classical
open GlobalTheory GlobalTheory.FockDegPf
open GlobalTheory.RealLift.PolRangePf GlobalTheory.KFixIrr
namespace GlobalTheory.FockDegPf
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ} (w : ι) (c : Matrix (Ix P Q) (Ix R S) ℂ) (k : ℕ)
    (T : ⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S) (hT : T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S k) :
    atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w (heisOp c) T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S (k + 1) := by
  have hle : GlobalTheory.KFixIrr.degLE ι P Q R S k ≤ (GlobalTheory.KFixIrr.degLE ι P Q R S (k + 1)).comap
      (atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w (heisOp c)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, GlobalTheory.RealLift.atPl_tprod]
    refine tprod_mem_degLE _ ?_
    have e1 : ∑ v, (Function.update f w (heisOp c (f w)) v).totalDegree =
        ∑ v, Function.update (fun v => (f v).totalDegree) w (heisOp c (f w)).totalDegree v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      exact Function.apply_update (fun _ p => MvPolynomial.totalDegree p) f w _ v
    rw [e1, Finset.sum_update_of_mem (Finset.mem_univ w)]
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ w)] at hf
    have := heisOp_totalDegree_le c (f w)
    omega
  exact hle hT
end GlobalTheory.FockDegPf
