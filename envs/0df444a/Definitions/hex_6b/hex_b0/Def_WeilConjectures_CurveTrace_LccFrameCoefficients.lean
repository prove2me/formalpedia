-- Prove2me | Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
-- name    : WeilConjectures_CurveTrace_LccFrameCoefficients
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:45.803718+00:00
-- url     : https://prove2.me/theorems/6bb06ae7-b751-5add-b22b-16df274b1c05
-- title:
--   Deck transformations act on sections; coefficients as a representation
-- statement:
--   Let $L$ be an abelian sheaf on $X_{ét}$ and $M$ an abelian group; a frame cover of $L$ is an étale $P$ over $U$ with a frame $z:M\to L(P)$ (a trivialization $L|_P\cong\underline M$) representing frames over $U$.
--   - `sectionAction R F e`: the action of an automorphism $e$ of $M$ on sections over $P$, through the deck transformation of $e$.
--   - `Group M` $=\operatorname{Aut}(M)$ as a multiplicative group; `coefficientRepresentation`: its tautological representation on a $\mathbb Z/n$-module $M$.
--   - For a finite frame cover of a sheaf killed by $n$: `coefficientModule`, the $\mathbb Z/n$-module structure on $M$; `representation`, the resulting representation.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_50.Def_WeilConjectures_CurveTrace_LccAction
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Deck transformations act on sections; coefficients as a representation -/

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

/-- The action of an automorphism of the coefficients on sections over the frame cover. -/
def sectionAction (F : SmallEtaleAbelianSheaf X) (e : M ≃+ M) :
    Γs F R.P ≃+ Γs F R.P where
  toFun := F.obj.map (deck R e).op
  invFun := F.obj.map (deck R e.symm).op
  left_inv x := by
    rw [map_map, deck_symm_comp, op_id, F.obj.map_id]
    rfl
  right_inv x := by
    rw [map_map, deck_comp_symm, op_id, F.obj.map_id]
    rfl
  map_add' := map_add _

@[simp] theorem sectionAction_refl (F : SmallEtaleAbelianSheaf X) :
    sectionAction R F (AddEquiv.refl M) = AddEquiv.refl _ := by
  ext x
  change F.obj.map (deck R (AddEquiv.refl M)).op x = x
  rw [deck_refl, op_id, F.obj.map_id]
  rfl

theorem frame_injective [Nonempty R.P.left] : Function.Injective R.z := by
  intro x y hxy
  obtain ⟨p⟩ := ‹Nonempty R.P.left›
  have h : Phi R.z (𝟙 R.P) (LocallyConstant.const _ x) =
      Phi R.z (𝟙 R.P) (LocallyConstant.const _ y) := by rw [Phi_const, Phi_const, hxy]
  exact DFunLike.congr_fun ((R.frame R.P (𝟙 R.P)).1 h) p

theorem coefficient_nsmul [Nonempty R.P.left] {n : ℕ} (hn : n • 𝟙 L = 0) (m : M) :
    n • m = 0 := by
  apply frame_injective R
  rw [map_nsmul, map_zero]
  have h := congrArg (fun f : L ⟶ L ↦ f.hom.app (op R.P) (R.z m)) hn
  change n • R.z m = 0 at h
  exact h

/-- The automorphism group of the coefficient group, as a multiplicative group. -/
abbrev Group (M : Type u) [AddCommGroup M] := Multiplicative (AddAut M)

/-- The tautological representation of the automorphism group on the coefficients. -/
def coefficientRepresentation {n : ℕ} [Module (ZMod n) M] :
    Representation (ZMod n) (Group M) M :=
  representationOfCoeffAction (fun g : Group M ↦ g.toAdd) rfl (fun _ _ ↦ rfl)

end FrameCover

namespace FiniteFrameCover

open FrameCover

variable {X : Scheme.{0}} [Nonempty X] {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] (R : FiniteFrameCover L M)

theorem nonempty_total : Nonempty R.P.left := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨p, -⟩ := R.surjective.surj x
  exact ⟨p⟩

/-- The `ZMod n`-module structure on the coefficients of a sheaf killed by `n`. -/
@[instance_reducible] def coefficientModule {n : ℕ} (hn : n • 𝟙 L = 0) : Module (ZMod n) M :=
  letI := R.nonempty_total
  AddCommGroup.zmodModule (coefficient_nsmul R.toRelRepr hn)

/-- The representation of the automorphism group on the coefficients of a finite frame cover. -/
def representation {n : ℕ} (hn : n • 𝟙 L = 0) :
    letI := R.coefficientModule hn
    Representation (ZMod n) (FrameCover.Group M) M :=
  letI := R.coefficientModule hn
  coefficientRepresentation

end FiniteFrameCover
end WeilConjectures.CurveTrace


