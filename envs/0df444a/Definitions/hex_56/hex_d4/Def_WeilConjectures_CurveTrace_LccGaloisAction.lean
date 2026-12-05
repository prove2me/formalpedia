-- Prove2me | Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
-- name    : WeilConjectures_CurveTrace_LccGaloisAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:44.720197+00:00
-- url     : https://prove2.me/theorems/56d4f99f-0fab-5321-a056-7c97d25eb1bf
-- title:
--   Deck transformations of a frame cover
-- statement:
--   Let $L$ be an abelian sheaf on $X_{ét}$ and $M$ an abelian group; a frame cover of $L$ is an étale $P$ over $U$ with a frame $z:M\to L(P)$ (a trivialization $L|_P\cong\underline M$) representing frames over $U$. `deck R e`: for an automorphism $e$ of $M$, the endomorphism of $P$ over $U$ whose frame is $z\circ e$; it is functorial (`deck_refl`, `deck_trans`) and `deckIso R e` is the corresponding automorphism.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7c.hex_ca.Def_WeilConjectures_TraceFormula_FinitenessCoverIsom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Deck transformations of a frame cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FrameCover

universe u
variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}
  {M : Type u} [AddCommGroup M] {U : X.Etale}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : RelRepr L M U)

/-- The deck transformation of the frame cover attached to an automorphism of the coefficients. -/
def deck (e : M ≃+ M) : R.P ⟶ R.P :=
  (R.surj R.π (R.z.comp e.toAddMonoidHom) (R.frame.comp_addEquiv e)).choose

@[simp] theorem deck_over (e : M ≃+ M) : deck R e ≫ R.π = R.π :=
  (R.surj R.π (R.z.comp e.toAddMonoidHom) (R.frame.comp_addEquiv e)).choose_spec.1

@[simp] theorem deck_frame (e : M ≃+ M) :
    frRes R.z (deck R e) = R.z.comp e.toAddMonoidHom :=
  (R.surj R.π (R.z.comp e.toAddMonoidHom) (R.frame.comp_addEquiv e)).choose_spec.2

@[simp] theorem deck_refl : deck R (AddEquiv.refl M) = 𝟙 R.P := by
  apply R.inj
  · simp
  · rw [deck_frame, frRes_id]
    rfl

theorem deck_trans (e f : M ≃+ M) :
    deck R (e.trans f) = deck R f ≫ deck R e := by
  apply R.inj
  · simp [Category.assoc]
  · rw [deck_frame, ← frRes_frRes, deck_frame]
    change R.z.comp (e.trans f).toAddMonoidHom =
      (frRes R.z (deck R f)).comp e.toAddMonoidHom
    rw [deck_frame]
    rfl

@[simp] theorem deck_symm_comp (e : M ≃+ M) : deck R e.symm ≫ deck R e = 𝟙 R.P := by
  rw [← deck_trans, AddEquiv.self_trans_symm, deck_refl]

@[simp] theorem deck_comp_symm (e : M ≃+ M) : deck R e ≫ deck R e.symm = 𝟙 R.P := by
  rw [← deck_trans, AddEquiv.symm_trans_self, deck_refl]

/-- The deck transformation as an automorphism of the frame cover. -/
def deckIso (e : M ≃+ M) : R.P ≅ R.P where
  hom := deck R e
  inv := deck R e.symm
  hom_inv_id := deck_comp_symm R e
  inv_hom_id := deck_symm_comp R e

end WeilConjectures.CurveTrace.FrameCover


