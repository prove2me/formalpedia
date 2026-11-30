-- Prove2me | Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexProjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T07:39:28.367566+00:00
-- url     : https://prove2.me/theorems/4885dc36-9f88-581a-ab37-3328920adad6
-- title:
--   Complex Projective
-- statement:
--   Definitions and structural lemmas for Complex Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
abbrev CP (N : ℕ) := ℙ ℂ (Fin (N + 1) → ℂ)
variable {N : ℕ}
namespace CP
def conjVec : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) where
  toFun w k := starRingEnd ℂ (w k)
  map_add' w w' := by ext k; simp
  map_smul' c w := by ext k; simp
lemma conjVec_injective : Function.Injective (conjVec (N := N)) := by
  intro w w' h
  ext k
  exact (starRingEnd ℂ).injective (congrFun h k)
lemma conjVec_ne_zero {w : Fin (N + 1) → ℂ} (hw : w ≠ 0) : conjVec w ≠ 0 :=
  fun h => hw (conjVec_injective (h.trans (map_zero _).symm))
def conj : CP N → CP N := Projectivization.map (conjVec (N := N)) conjVec_injective
end CP
variable {A : Type*} [CommRing A]
abbrev evalAt (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (f : MvPolynomial (Fin (N + 1)) A) : ℂ :=
  eval₂ ρ w f
attribute [local instance] MvPolynomial.gradedAlgebra
def vanishingAt (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) : Ideal (MvPolynomial (Fin (N + 1)) A) :=
  RingHom.ker (eval₂Hom ρ w)
lemma mem_vanishingAt (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (f : MvPolynomial (Fin (N + 1)) A) :
    f ∈ vanishingAt ρ w ↔ evalAt ρ w f = 0 := RingHom.mem_ker
def projPointOf (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (hw : w ≠ 0) : projectiveSpace A N where
  asHomogeneousIdeal := (vanishingAt ρ w).homogeneousCore (ProjSpace.grading A N)
  isPrime := (RingHom.ker_isPrime _).homogeneousCore
  not_irrelevant_le := by
    intro h
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra! h'
      exact hw (funext h')
    have hX : (X k : MvPolynomial (Fin (N + 1)) A) ∈ HomogeneousIdeal.irrelevant
        (ProjSpace.grading A N) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (ProjSpace.X_mem k) one_ne_zero]
    have := Ideal.toIdeal_homogeneousCore_le _ _ (h hX)
    rw [mem_vanishingAt] at this
    simp [evalAt] at this
    exact hk this
def projPoint (ρ : A →+* ℂ) (v : CP N) : projectiveSpace A N :=
  projPointOf ρ v.rep v.rep_nonzero
end
end GroundTheory.Heights₂.Heights


