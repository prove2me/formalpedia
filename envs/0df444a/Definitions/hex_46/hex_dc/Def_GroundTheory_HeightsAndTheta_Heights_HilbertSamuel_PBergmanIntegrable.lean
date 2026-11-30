-- Prove2me | Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:39.377737+00:00
-- url     : https://prove2.me/theorems/46dcafb8-8ed1-43c3-8998-9912407b335e
-- title:
--   PBergman Integrable
-- statement:
--   Definitions and structural lemmas for PBergman Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanIntegrable.lean

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_isOpenPosMeasure_4d923ce45bd2
import Theorems.hex_4c.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_continuous_03f0486d7cee
import Theorems.hex_54.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_eq_434ce352ae69
import Theorems.hex_ed.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_self_ffd278effa7d
import Theorems.hex_1a.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_continuous_a4e05b17c451
import Theorems.hex_69.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_nonneg_5acc8821e37f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M SectionPairing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace BergmanIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
def SectionInnerProductSpace (V : Submodule ℂ (Fin A.n → X → ℂ)) : Type := V
variable (V : Submodule ℂ (Fin A.n → X → ℂ))
instance : AddCommGroup (SectionInnerProductSpace V) := inferInstanceAs (AddCommGroup V)
instance : Module ℂ (SectionInnerProductSpace V) := inferInstanceAs (Module ℂ V)
instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (SectionInnerProductSpace V) :=
  inferInstanceAs (FiniteDimensional ℂ V)
def val : SectionInnerProductSpace V →ₗ[ℂ] (Fin A.n → X → ℂ) := V.subtype
theorem val_mem (v : SectionInnerProductSpace V) : val V v ∈ V := (show V from v).2
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (W : Weight L) (dV : SmoothVolume A) (n : ℕ)
omit [CompactSpace X] [T2Space X] [BorelSpace X] in

theorem integral_pairing_self (s : Fin A.n → X → ℂ) :
    ∫ x, pairing W n s s x ∂dV.μ = ((sectionL2NormSq W dV n s : ℝ) : ℂ) := by
  simp_rw [pairing_self]
  exact integral_ofReal
theorem pairing_integrable {s t : Fin A.n → X → ℂ} (hs : s ∈ L.sections n)
    (ht : t ∈ L.sections n) : Integrable (pairing W n s t) dV.μ := by
  have := dV.isProb
  exact integrableOn_univ.1
    ((pairing_continuous W n hs ht).continuousOn.integrableOn_compact isCompact_univ)
@[instance_reducible]
def core (hV : V ≤ L.sections n) : InnerProductSpace.Core ℂ (SectionInnerProductSpace V) where
  inner v w := ∫ x, pairing W n (val V v) (val V w) x ∂dV.μ
  conj_inner_symm v w := by
    show conj (∫ x, pairing W n (val V w) (val V v) x ∂dV.μ) =
      ∫ x, pairing W n (val V v) (val V w) x ∂dV.μ
    rw [← integral_conj]
    congr 1
    funext x
    simp only [pairing, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  re_inner_nonneg v := by
    show 0 ≤ RCLike.re (∫ x, pairing W n (val V v) (val V v) x ∂dV.μ)
    rw [integral_pairing_self, RCLike.re_to_complex, Complex.ofReal_re]
    exact integral_nonneg fun x ↦ ptNormSq_nonneg W n _ x
  add_left u v w := by
    show ∫ x, pairing W n (val V (u + v)) (val V w) x ∂dV.μ =
      ∫ x, pairing W n (val V u) (val V w) x ∂dV.μ + ∫ x, pairing W n (val V v) (val V w) x ∂dV.μ
    rw [← integral_add (pairing_integrable W dV n (hV (val_mem V u)) (hV (val_mem V w)))
      (pairing_integrable W dV n (hV (val_mem V v)) (hV (val_mem V w))), map_add]
    congr 1
    funext x
    simp only [pairing, Pi.add_apply, map_add]
    ring
  smul_left u w r := by
    show ∫ x, pairing W n (val V (r • u)) (val V w) x ∂dV.μ =
      conj r * ∫ x, pairing W n (val V u) (val V w) x ∂dV.μ
    rw [← integral_const_mul, map_smul]
    congr 1
    funext x
    simp only [pairing, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  definite v h := by
    have hs : val V v ∈ L.sections n := hV (val_mem V v)
    have hl : sectionL2NormSq W dV n (val V v) = 0 := by
      have h' : ((sectionL2NormSq W dV n (val V v) : ℝ) : ℂ) = 0 := by
        rw [← integral_pairing_self]
        exact h
      exact_mod_cast h'
    have hpt : ∀ x, ptNormSq W n (val V v) x = 0 := by
      intro x
      by_contra hx
      have := dV.isProb
      have := isOpenPosMeasure dV
      have hpos := (ptNormSq_continuous W n hs).integral_pos_of_hasCompactSupport_nonneg_nonzero
        (μ := dV.μ) (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
        (fun y ↦ ptNormSq_nonneg W n _ y) hx
      rw [sectionL2NormSq] at hl
      linarith
    have hzero : val V v = 0 := by
      funext j x
      by_cases hx : x ∈ (A.chart j).source
      · have h1 := pairing_eq W n hs hs j hx
        rw [pairing_self, hpt x, Complex.conj_mul'] at h1
        have h2 : ‖val V v j x‖ ^ 2 * Real.exp (-(n : ℝ) * W.φ j x) = 0 := by
          exact_mod_cast h1.symm
        have h3 := (mul_eq_zero.1 h2).resolve_right (Real.exp_pos _).ne'
        simpa using h3
      · exact hs.2.2 j x hx
    exact (Subtype.ext hzero : (show V from v) = 0)
end BergmanIntegrable
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


