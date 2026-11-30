-- Prove2me | solution 1 for GlobalTheory.AdelicUnimod.adelic_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:29:29.413624+00:00
-- url     : https://prove2.me/submissions/ddb446fe-404d-4bda-9f41-08c45c2c8fd3

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Theorems.hex_1d.hex_b1.Thm_GlobalTheory_AdelicUnimod_map_inv_eq
import Theorems.hex_03.hex_b8.Thm_GlobalTheory_AdelicUnimod_finite_unimodular
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_26.hex_62.Thm_Formalism_REAL_indefinite_unitary_unimodular
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AdelicUnimod
namespace GlobalTheory.AdelicUnimod
theorem _root_.solution : ∀ (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf], (∀ g : I.GA, Measure.map (fun x => g * x) (I.muA μf) = I.muA μf) ∧ (∀ g : I.GA, Measure.map (fun x => x * g) (I.muA μf) = I.muA μf) ∧ Measure.map (fun x : I.GA => x⁻¹) (I.muA μf) = I.muA μf ∧ (∀ g : I.Gf, Measure.map (fun x => x * g) μf = μf) ∧ ∀ U : Set I.GA, IsOpen U → U.Nonempty → 0 < I.muA μf U := by
  intro I μf _ _
  obtain ⟨_, _, _, -⟩ := GlobalTheory.CongTop.adelic_topology I
  haveI : μf.IsMulRightInvariant := ⟨finite_unimodular I μf⟩
  haveI : ∀ v, (Formalism.REAL.muG (I.ε v)).IsMulRightInvariant := fun v => ⟨Formalism.REAL.indefinite_unitary_unimodular _ _⟩
  haveI : ∀ v, (Formalism.REAL.muG (I.ε v)).IsHaarMeasure := fun v => by unfold Formalism.REAL.muG; infer_instance
  haveI : (Measure.pi fun v => Formalism.REAL.muG (I.ε v)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (Measure.pi fun v => Formalism.REAL.muG (I.ε v)).IsMulRightInvariant := Measure.pi.isMulRightInvariant _
  haveI : (I.muA μf).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  haveI : (I.muA μf).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  exact ⟨map_mul_left_eq_self _, map_mul_right_eq_self _, map_inv_eq _, finite_unimodular I μf,
    fun U hU hne => hU.measure_pos _ hne⟩
end GlobalTheory.AdelicUnimod
