-- Prove2me | solution 1 for LevelTowerAlt.Sg.frm_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:35:29.064587+00:00
-- url     : https://prove2.me/submissions/716c1818-e97c-4fdf-bb7e-57cc67e96780

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Definitions.hex_cf.hex_d7.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HolomorphicFamilySmoothHermitian
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace LevelTowerAlt.Sg
theorem _root_.solution {f : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} (hf : Function.Injective f) (e : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) :
    (frm f e).det ≠ 0 := by
  rw [frm, det_smul, ← RingHom.map_det]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)) ?_
  rw [eq_intCast, Int.cast_ne_zero]
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have h1 : f (∑ k, v k • e k) = 0 := by
    refine e.ext fun l => ?_
    have := congrFun h0 l
    simpa [Matrix.vecMul, dotProduct, map_sum, LinearMap.sum_apply] using this
  have h2 : ∑ k, v k • e k = 0 := hf (by rw [h1, map_zero])
  exact hv (funext (Fintype.linearIndependent_iff.1 e.linearIndependent v h2))
end LevelTowerAlt.Sg
