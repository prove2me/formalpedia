-- Prove2me | Definitions.hex_e9.hex_98.Def_USubmissionJointThirtyReindex
-- name    : USubmissionJointThirtyReindex
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:29:41.211233+00:00
-- url     : https://prove2.me/theorems/e998fa7d-d311-542d-bf38-d141d25d4ae1
-- title:
--   U module Submission.JointThirtyReindex
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_2d.hex_34.Def_USubmissionJointThirtyDifferential

namespace GridRefinement.JointThirty

universe u

variable {F : Type u} [Field F] {n m : ℕ}

/-- Renumbering points does not affect the hypotheses on their loci or genericity. -/
def reindexPositions (P : GridPositions F n m) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) : GridPositions F n m :=
  ⟨P.z ∘ σ, P.w ∘ σ, P.a ∘ τ, P.b ∘ τ⟩

lemma generalPosition_reindex {B : Subfield F} {P : GridPositions F n m}
    (h : GeneralPosition B P) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    GeneralPosition B (reindexPositions P σ τ) := by
  let left (d : ℕ) : Fin n × Fin d ≃ Fin n × Fin d := σ.prodCongr (Equiv.refl _)
  let right (d : ℕ) : Fin m × Fin d ≃ Fin m × Fin d := τ.prodCongr (Equiv.refl _)
  cases h with
  | planePlane h =>
    refine .planePlane ?_
    convert h.comp _ ((left 2).sumCongr (right 2)).injective using 1
    funext x
    cases x <;> rfl
  | planeCurve g hg hr hj hd =>
    refine .planeCurve g hg (fun j => hr (τ j)) ?_ (hd.comp τ.injective)
    convert hj.comp _ ((left 2).sumCongr τ).injective using 1
    funext x
    cases x <;> rfl
  | curvePlane f hf hd hl hj =>
    refine .curvePlane f hf hd (fun i => hl (σ i)) ?_
    convert hj.comp _ ((left 1).sumCongr (right 2)).injective using 1
    funext x
    cases x <;> rfl
  | curveCurve f g hf hg hfd hgd hfs hgs hl hr hj hd hu =>
    refine .curveCurve f g hf hg hfd hgd hfs hgs (fun i => hl (σ i)) (fun j => hr (τ j))
      ?_ (hd.comp τ.injective) hu
    convert hj.comp _ ((left 1).sumCongr τ).injective using 1
    funext x
    cases x <;> rfl

end GridRefinement.JointThirty


