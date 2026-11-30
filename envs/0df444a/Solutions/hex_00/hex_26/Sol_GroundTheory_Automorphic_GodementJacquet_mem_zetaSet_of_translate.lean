-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.mem_zetaSet_of_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:12.197226+00:00
-- url     : https://prove2.me/submissions/01beafaa-9920-4c24-9dfa-575db365d5c5

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_fb.hex_6f.Thm_GroundTheory_Automorphic_GodementJacquet_zetaIntegral_translate
import Theorems.hex_ad.hex_a3.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_comp_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {R R' : RatFunc ℂ}
    (hR : R ∈ zetaSet π μ) (a : GL (Fin n) F)
    (hR' : ∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → R'.eval (RingHom.id ℂ) (qs F s) =
      detPow a (s + ((n : ℂ) - 1) / 2) * R.eval (RingHom.id ℂ) (qs F s)) :
    R' ∈ zetaSet π μ := by
  obtain ⟨Φ, v, ℓ, hΦ, hℓ, s₀, hZ⟩ := hR
  obtain ⟨s₁, hs₁⟩ := hR'
  refine ⟨fun Y => Φ (((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * Y), v,
    Representation.dual π a ℓ, hΦ.comp_mul_left a⁻¹, smooth_apply_mem _ hℓ a, max s₀ s₁,
    fun s hs => ?_⟩
  rw [zetaIntegral_translate, hZ s ((le_max_left _ _).trans_lt hs),
    hs₁ s ((le_max_right _ _).trans_lt hs)]
end GroundTheory.Automorphic.GodementJacquet
