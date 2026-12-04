-- Prove2me | solution 1 for GlobalTheory.DepthBoundTest.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:34.99539+00:00
-- url     : https://prove2.me/submissions/74a6ada3-3070-4929-b037-461e63a8df79

import Mathlib
import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FormAtOfClause
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Theorems.hex_f4.hex_08.Thm_GlobalTheory_DepthBoundTest_theta_mem_lattice
import Theorems.hex_ce.hex_05.Thm_GlobalTheory_DepthBoundTest_depth_scale
import Theorems.hex_4e.hex_3a.Thm_GlobalTheory_DepthBoundTest_level_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_30.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RPfVal_nnW_not_mem
import Theorems.hex_16.hex_48.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RPfVal_vAdd_sW
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthBoundTest
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
variable {D : D7}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
namespace GlobalTheory.DepthBoundTest
theorem _root_.solution (Tp : ParamsT D L P) (hK : DV.KapDef D) {T : Top D} (h : LawsP T)
    (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (nuWW : ℕ → HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ)
    {j : ℕ} (hj : InR D j) (la : HeightOneSpectrum (𝓞 T.Q.c.F))
    (hg : ∀ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 T.Q.c.F) ∉ la.asIdeal) (y : (recPJ h j hj).Pt la) :
    (recPJ h j hj).depth (runOf Tp hK (recB h.toLawsCore) hinj EX nuWW j).S.sW (lR Tp hK j) la y =
        (recPJ h j hj).depth 1 (lR Tp hK j) la y + (((ramOverZ la : ℝ) * clOf (lR Tp hK j) la : ℝ) : EReal) ∧
      (∀ f ∈ T.th j (lR Tp hK j), ∃ F ∈ (recPJ h j hj).thAll (lR Tp hK j), F.1 = f) ∧
      (lR Tp hK j).n = Tp.nWn ∧ (T.Q.l.M : ℕ) = D.host.g 0 * D.host.g 1 := by
  refine ⟨?_, fun f hf => theta_mem_lattice Tp hK h hj hf, rfl, level_eq h⟩
  have hv := RPfVal.vAdd_sW (recB h.toLawsCore) hinj EX (lR Tp hK j) la hg
  have hnn := RPfVal.nnW_not_mem (recB h.toLawsCore) hinj EX (lR Tp hK j) la hg
  have hne : (runOf Tp hK (recB h.toLawsCore) hinj EX nuWW j).S.sW ≠ 0 := by
    refine mul_ne_zero (fun h0 => hnn (h0 ▸ la.asIdeal.zero_mem)) ?_
    have hq : D.host.q.Prime := D.host.hyp.1
    have hd : D.host.d.Prime := D.host.hyp.2.1
    exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero _ D.host.QS_pos.ne') (pow_ne_zero _ hq.ne_zero))
      (pow_ne_zero _ hd.ne_zero))
  rw [depth_scale _ _ hne, ← hv]
  rfl
end GlobalTheory.DepthBoundTest
