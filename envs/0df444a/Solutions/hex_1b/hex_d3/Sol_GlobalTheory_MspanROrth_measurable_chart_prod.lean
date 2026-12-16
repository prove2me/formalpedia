-- Prove2me | solution 1 for GlobalTheory.MspanROrth.measurable_chart_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:52:16.444585+00:00
-- url     : https://prove2.me/submissions/4fbb7f9e-4b1f-4cd0-a885-4bc9831b48f1

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_93.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousColConvIntegrand
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurableCompInfGLProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fa.hex_67.Thm_GlobalTheory_ConstTermSmooth_Good_continuousOn_chart
import Theorems.hex_3b.hex_b1.Thm_GlobalTheory_ConstTermSmooth_continuousOn_chart
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host GlobalTheory.Published GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.Petersson
open scoped nonZeroDivisors ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.MspanROrth
open GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {ω : HChar E}
namespace GlobalTheory.MspanROrth
theorem _root_.solution {F : GA E a → ℂ} (hF : Continuous F) :
    Measurable fun p : GA E a × Lie E a => chart F p.1 p.2 := by
  classical
  have h1 := GlobalTheory.ConstTermSmooth.continuousOn_chart (E := E) (a := a) hF
  have e : (fun p : GA E a × Lie E a => chart F p.1 p.2) =
      (Set.univ ×ˢ invSet E a).piecewise (fun p : GA E a × Lie E a => chart F p.1 p.2) (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ (Set.univ ×ˢ invSet E a : Set (GA E a × Lie E a))
    · rw [Set.piecewise_eq_of_mem _ _ _ hp]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp]
      exact dif_neg fun h => hp ⟨Set.mem_univ _, h⟩
  rw [e]
  exact h1.measurable_piecewise continuousOn_const (isOpen_univ.prod isOpen_invSet).measurableSet
end GlobalTheory.MspanROrth
