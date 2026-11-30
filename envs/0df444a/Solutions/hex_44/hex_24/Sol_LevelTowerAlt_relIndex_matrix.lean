-- Prove2me | solution 1 for LevelTowerAlt.relIndex_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:11.174422+00:00
-- url     : https://prove2.me/submissions/300cfd59-7924-4adb-b8d0-b8e948f6ecd7

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_50.hex_53.Thm_LevelTowerAlt_index_range
import Theorems.hex_74.hex_07.Thm_LevelTowerAlt_relIndex_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
namespace LevelTowerAlt
theorem _root_.solution {r : ℕ} {v w : Fin r → M} (hv : LinearIndependent (𝓞 E) v)
    (hw : LinearIndependent (𝓞 E) w) (A : Matrix (Fin r) (Fin r) (𝓞 E)) (hA : ∀ b, w b = ∑ a, A a b • v a) :
    A.det ≠ 0 ∧ (Submodule.span (𝓞 E) (Set.range w)).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup = (Algebra.norm ℤ A.det).natAbs := by
  classical
  set V := Submodule.span (𝓞 E) (Set.range v) with hV
  let bV : Module.Basis (Fin r) (𝓞 E) V := Module.Basis.span hv
  haveI : Module.Free (𝓞 E) V := Module.Free.of_basis bV
  haveI : Module.Finite (𝓞 E) V := Module.Finite.of_basis bV
  let f : V →ₗ[𝓞 E] V := Matrix.toLin bV bV A
  have hfb : ∀ b, ((f (bV b) : V) : M) = w b := by
    intro b
    simp only [f, Matrix.toLin_self, Submodule.coe_sum, Submodule.coe_smul, hA b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Module.Basis.span_apply]
  have hw' : LinearIndependent (𝓞 E) (fun b => f (bV b)) := by
    apply LinearIndependent.of_comp V.subtype
    convert hw using 1
    funext b
    exact hfb b
  have hfeq : f = (Finsupp.linearCombination (𝓞 E) (fun b => f (bV b))) ∘ₗ bV.repr.toLinearMap := by
    apply bV.ext
    intro b
    simp
  have hinj : Function.Injective f := by
    rw [hfeq]
    rw [LinearMap.coe_comp]
    exact Function.Injective.comp hw' bV.repr.injective
  have hdet : LinearMap.det f = A.det := LinearMap.det_toLin bV A
  have hrange : (LinearMap.range f).map V.subtype = Submodule.span (𝓞 E) (Set.range w) := by
    have hfw : (fun b => ((f (bV b) : V) : M)) = w := funext hfb
    rw [LinearMap.range_eq_map, ← bV.span_eq, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp, ← hfw]
    rfl
  refine ⟨?_, ?_⟩
  · intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hc0
    have hr : ⇑(bV.repr (bV.equivFun.symm c)) = c := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have h1 : f (bV.equivFun.symm c) = 0 := by
      simp only [f]
      rw [Matrix.toLin_apply, hr, hc]
      simp
    have h2 := congrArg bV.equivFun (hinj (h1.trans (map_zero f).symm))
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h2
  · have hm := relIndex_map V.subtype V.injective_subtype (LinearMap.range f) ⊤
    rw [hrange, Submodule.map_subtype_top] at hm
    rw [hm, Submodule.top_toAddSubgroup, AddSubgroup.relIndex_top_right, index_range f hinj, hdet]
end LevelTowerAlt
