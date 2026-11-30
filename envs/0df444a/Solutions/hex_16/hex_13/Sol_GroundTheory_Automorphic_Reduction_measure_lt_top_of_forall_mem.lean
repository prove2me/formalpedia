-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.measure_lt_top_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:36.771403+00:00
-- url     : https://prove2.me/submissions/25202721-caf2-427d-948e-9ff74e1afc21

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_f2.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasurable
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory TopologicalSpace
open scoped NumberField.AdeleRing RestrictedProduct ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {n : ℕ} (μ : Measure (AdelicGLn.AdelicGL K n))
    [μ.IsHaarMeasure] {E : Set (AdelicGLn.AdelicGL K n)}
    (S : ∀ w : InfinitePlace K, Set (GL (Fin n) w.Completion))
    (hS : ∀ w, (Measure.haar : Measure (GL (Fin n) w.Completion)) (S w) < ⊤)
    {F : Set (AdelicGLn.FiniteAdelicGL K n)} (hF : IsCompact F)
    (hE : ∀ g ∈ E, (∀ w, infAt w g ∈ S w) ∧ (AdelicGLn.prodEquiv K n g).2 ∈ F) : μ E < ⊤ := by
  set e := infFinEquiv (K := K) (n := n) with he
  set ρ : Measure ((Π w : InfinitePlace K, GL (Fin n) w.Completion) × AdelicGLn.FiniteAdelicGL K n) :=
    (Measure.pi fun w => (Measure.haar : Measure (GL (Fin n) w.Completion))).prod
      (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n)) with hρ
  have hν : (Measure.map e μ).IsHaarMeasure :=
    MulEquiv.isHaarMeasure_map μ e.toMulEquiv e.continuous e.symm.continuous
  have heq := Measure.isMulLeftInvariant_eq_smul (Measure.map e μ) ρ
  set T := (Set.univ.pi S) ×ˢ F with hT
  have hET : E ⊆ e ⁻¹' T := fun g hg => ⟨fun w _ => (hE g hg).1 w, (hE g hg).2⟩
  have hmap : μ (e ⁻¹' T) = Measure.map e μ T :=
    (e.toHomeomorph.toMeasurableEquiv.map_apply T).symm
  have hρT : ρ T = (∏ w, (Measure.haar : Measure (GL (Fin n) w.Completion)) (S w)) *
      (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n)) F := by
    rw [hρ, hT, Measure.prod_prod, Measure.pi_pi]
  set c := (Measure.map e μ).haarScalarFactor ρ with hc
  calc μ E ≤ μ (e ⁻¹' T) := measure_mono hET
    _ = Measure.map e μ T := hmap
    _ = (c • ρ) T := by rw [← heq]
    _ < ⊤ := by
      rw [Measure.smul_apply, hρT, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top
        (ENNReal.prod_lt_top fun w _ => hS w) hF.measure_lt_top)
end GroundTheory.Automorphic.Reduction
