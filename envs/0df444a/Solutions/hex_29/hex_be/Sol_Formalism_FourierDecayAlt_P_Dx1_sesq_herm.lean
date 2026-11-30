-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.sesq_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:27.071752+00:00
-- url     : https://prove2.me/submissions/a6816406-82ab-4299-9cd5-d272533cbf3a

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {β : V → V → ℂ}
    (hS : P5.SesqOn U β) (hN : P5.NonnegOn U β) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    β y x = conj (β x y) := by
  have key : ∀ c : ℂ, β (x + c • y) (x + c • y) = β x x + conj c * β x y + c * (β y x + conj c * β y y) := by
    intro c
    have hxc : x + c • y ∈ U := U.add_mem hx (U.smul_mem c hy)
    rw [(hS x hx y hy _ hxc c).1, (hS x hx y hy x hx c).2, (hS x hx y hy y hy c).2]
  have hz : ∀ z ∈ U, (β z z).im = 0 := fun z hz => by
    have h := (Complex.le_def.mp (hN z hz)).2
    simpa using h.symm
  have h1 := hz _ (U.add_mem hx (U.smul_mem 1 hy))
  have h2 := hz _ (U.add_mem hx (U.smul_mem Complex.I hy))
  have hX := hz x hx
  have hY := hz y hy
  rw [key] at h1 h2
  simp [Complex.conj_I, Complex.mul_im, Complex.mul_re] at h1 h2
  apply Complex.ext <;> simp <;> linarith
end Formalism.FourierDecayAlt.P.Dx1
