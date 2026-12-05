-- Prove2me | Definitions.hex_6a.hex_8c.Def_WeilConjectures_CurveTrace_LccFrameDescent
-- name    : WeilConjectures_CurveTrace_LccFrameDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:34.110592+00:00
-- url     : https://prove2.me/theorems/6a8c5541-dc50-54da-bb80-fd863b3694db
-- title:
--   Galois descent of sections along a finite frame cover
-- statement:
--   Let $L$ be an abelian sheaf on $X_{ét}$ and $M$ an abelian group; a frame cover of $L$ is an étale $P$ over $U$ with a frame $z:M\to L(P)$ (a trivialization $L|_P\cong\underline M$) representing frames over $U$. Invariant sections over $P$ agree on any two maps with the same image in $U$. For a finite frame cover of $X$ and a sheaf $F$: restriction to $P$ is injective, `invariantSections R F` are the sections over $P$ fixed by all automorphisms of $M$, `restrictionToInvariants` and `sectionsEquivInvariants`: $F(X)\cong F(P)^{\operatorname{Aut}M}$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Galois descent of sections along a finite frame cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
open WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FrameCover

universe u
variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}
  {M : Type u} [AddCommGroup M] {U W : X.Etale}
  (R : RelRepr L M U)

theorem frSmul_const (f : M →+ Γs L W) (e : AddAut M) :
    frSmul f (LocallyConstant.const W.left e) = f.comp e.toAddMonoidHom := by
  ext m
  change Phi f (𝟙 W) (LocallyConstant.const W.left (e m)) = f (e m)
  rw [Phi_const, op_id, L.obj.map_id]
  rfl

theorem restrict_deck (t : W ⟶ R.P) (e : M ≃+ M) :
    frRes R.z (t ≫ deck R e) = (frRes R.z t).comp e.toAddMonoidHom := by
  rw [← frRes_frRes, deck_frame]
  rfl

variable [Finite M]

theorem difference_piece (t s : W ⟶ R.P) (hs : s ≫ R.π = t ≫ R.π) (e : AddAut M) :
    let d := dlt (R.frame.restrict t) (R.frame.restrict s)
    pcHom d e ≫ s = (pcHom d e ≫ t) ≫ deck R e := by
  dsimp only
  let d := dlt (R.frame.restrict t) (R.frame.restrict s)
  have hd : lcComap (pcHom d e) d = LocallyConstant.const _ e := by
    exact LocallyConstant.ext (apply_pcHom d e)
  apply R.inj
  · simp only [Category.assoc, deck_over, hs]
  · calc
      frRes R.z (pcHom d e ≫ s) = frRes (frRes R.z s) (pcHom d e) :=
        (frRes_frRes _ _ _).symm
      _ = frRes (frSmul (frRes R.z t) d) (pcHom d e) :=
        congrArg (fun f ↦ frRes f (pcHom d e)) (frSmul_dlt _ _).symm
      _ = frSmul (frRes (frRes R.z t) (pcHom d e)) (lcComap (pcHom d e) d) :=
        frRes_frSmul _ _ _
      _ = (frRes R.z (pcHom d e ≫ t)).comp e.toAddMonoidHom := by
        rw [hd, frSmul_const, frRes_frRes]
      _ = frRes R.z ((pcHom d e ≫ t) ≫ deck R e) := (restrict_deck _ _ _).symm

theorem matching_of_invariant (F : SmallEtaleAbelianSheaf X) (x : Γs F R.P)
    (hx : ∀ e : AddAut M, sectionAction R F e x = x)
    (t s : W ⟶ R.P) (hs : s ≫ R.π = t ≫ R.π) :
    F.obj.map t.op x = F.obj.map s.op x := by
  let d := dlt (R.frame.restrict t) (R.frame.restrict s)
  apply eq_of_pc F d
  intro e
  rw [map_map, map_map, difference_piece R t s hs e]
  exact ((map_map F (deck R e) (pcHom d e ≫ t) x).symm.trans
    (congrArg (fun y ↦ F.obj.map (pcHom d e ≫ t).op y) (hx e))).symm

end FrameCover

namespace FiniteFrameCover

open FrameCover

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  (F : SmallEtaleAbelianSheaf X)

omit [Finite M] in
private theorem covers_top (x : (topEtale X).left) :
    ∃ i : Unit, x ∈ Set.range ((fun _ : Unit ↦ toTop R.P) i).left := by
  obtain ⟨p, hp⟩ := R.surjective.surj x
  exact ⟨(), p, hp⟩

omit [Finite M] in
theorem restriction_injective : Function.Injective (F.obj.map (toTop R.P).op) := by
  intro x y h
  exact eq_of_fam F (fun _ : Unit ↦ toTop R.P) (covers_top R) (fun _ ↦ h)

theorem existsUnique_descended_section (x : Γs F R.P)
    (hx : ∀ e : AddAut M, sectionAction R.toRelRepr F e x = x) :
    ∃! y : Γs F (topEtale X), F.obj.map (toTop R.P).op y = x := by
  have hπ : R.π = toTop R.P := toTop_unique _ _
  obtain ⟨y, hy⟩ := exists_glue_fam F (fun _ : Unit ↦ toTop R.P) (covers_top R)
    (fun _ ↦ x) (by
      intro i j W a b hab
      exact matching_of_invariant R.toRelRepr F x hx a b (by simpa only [hπ] using hab.symm))
  refine ⟨y, hy (), ?_⟩
  intro z hz
  exact restriction_injective R F (hz.trans (hy ()).symm)

/-- Sections over the frame cover fixed by all automorphisms of the coefficients. -/
def invariantSections : AddSubgroup (Γs F R.P) where
  carrier := {x | ∀ e : AddAut M, sectionAction R.toRelRepr F e x = x}
  zero_mem' e := map_zero _
  add_mem' hx hy e := by rw [map_add, hx, hy]
  neg_mem' hx e := by rw [map_neg, hx]

omit [Finite M] in
theorem restriction_invariant (y : Γs F (topEtale X)) :
    F.obj.map (toTop R.P).op y ∈ invariantSections R F := by
  intro e
  change F.obj.map (deck R.toRelRepr e).op (F.obj.map (toTop R.P).op y) = _
  rw [map_map, toTop_unique (deck R.toRelRepr e ≫ toTop R.P) (toTop R.P)]

/-- Restriction of global sections to invariant sections over the frame cover. -/
def restrictionToInvariants : Γs F (topEtale X) →+ invariantSections R F where
  toFun y := ⟨F.obj.map (toTop R.P).op y, restriction_invariant R F y⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' y z := Subtype.ext (map_add _ y z)

/-- Global sections identified with invariant sections over the frame cover. -/
def sectionsEquivInvariants : Γs F (topEtale X) ≃+ invariantSections R F :=
  AddEquiv.ofBijective (restrictionToInvariants R F) ⟨
    fun y z h ↦ restriction_injective R F (congrArg Subtype.val h),
    fun x ↦ by
      obtain ⟨y, hy, -⟩ := existsUnique_descended_section R F x.val x.property
      exact ⟨y, Subtype.ext hy⟩⟩

@[simp] theorem sectionsEquivInvariants_apply (y : Γs F (topEtale X)) :
    (sectionsEquivInvariants R F y).val = F.obj.map (toTop R.P).op y := rfl

end FiniteFrameCover
end WeilConjectures.CurveTrace


