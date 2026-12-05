-- Prove2me | Definitions.hex_8c.hex_d5.Def_WeilConjectures_TraceFormula_ProjOShLimit
-- name    : WeilConjectures_TraceFormula_ProjOShLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:25.861383+00:00
-- url     : https://prove2.me/theorems/8cd5e471-e36d-588a-9e7e-5ba8013ad3e8
-- title:
--   Étale neighbourhoods and strict henselizations under limits
-- statement:
--   - `mkN`, `mkNHom`: étale neighbourhoods of a geometric point and their maps; germs are compatible with them.
--   - For a cofiltered limit, `stageN` and `canonN` give the neighbourhoods at each stage and their comparison, used to compute `rho` on germs.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale neighbourhoods and strict henselizations under limits -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Nbhd

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ S}

/-- The étale neighbourhood of `s` given by `V` and a lift `l` of `s`. -/
def mkN (V : S.Etale) (l : Spec (.of Ω) ⟶ V.left) (hl : l ≫ V.hom = s) : Nbhd s :=
  ⟨V, Over.homMk l hl⟩

/-- A morphism of étale neighbourhoods given by a morphism compatible with the lifts. -/
def mkNHom {N M : Nbhd s} (f : N.1 ⟶ M.1) (hf : N.2.left ≫ f.left = M.2.left) : N ⟶ M :=
  ⟨f, by
    refine Over.OverMorphism.ext ?_
    exact hf⟩

lemma pt_comp {N M : Nbhd s} (b : N ⟶ M) : N.2.left ≫ b.1.left = M.2.left :=
  congrArg (fun x ↦ CommaMorphism.left x) b.2

lemma germ_eq {N M : Nbhd s} (b : N ⟶ M) (r : Γ(M.1.left, ⊤)) :
    colimit.ι (shDiagram s) (op N) (b.1.left.appTop r) = colimit.ι (shDiagram s) (op M) r :=
  colimit.w_apply (shDiagram s) b.op r

end Nbhd

section BcN

variable {X X' : Scheme.{u}} (g : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

lemma bcNpt_fst (V : Nbhd (s' ≫ g)) :
    ((bcN g s').obj V).2.left ≫ pullback.fst V.1.hom g = V.2.left := by
  change pullback.lift V.2.left s' _ ≫ _ = _
  exact pullback.lift_fst _ _ _

lemma bcNpt_snd (V : Nbhd (s' ≫ g)) :
    ((bcN g s').obj V).2.left ≫ pullback.snd V.1.hom g = s' := by
  change pullback.lift V.2.left s' _ ≫ _ = _
  exact pullback.lift_snd _ _ _

end BcN

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I] {E : I ⥤ Y.Etale}
  [∀ i, IsAffine (E.obj i).left] {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ c.pt)

variable (l : I) (W : (E.obj l).left.Etale) [IsAffine W.left]
  (lz : Spec (.of Ω) ⟶ (limObj (c := c) l W).left) (hlz : lz ≫ (limObj (c := c) l W).hom = s')

/-- The projection from the limit to a stage. -/
abbrev stπ (j : Over l) : (limObj (c := c) l W).left ⟶ (stageObj l W j).left :=
  (stageCone (c := c) l W).π.app j

omit [∀ i, IsAffine (E.obj i).left] [IsSepClosed Ω] [IsAffine W.left] in
include hp hlz in
lemma stageN_cond (j : Over l) : (lz ≫ stπ l W j) ≫ (stageObj l W j).hom = s' ≫ p := by
  rw [Category.assoc]
  erw [canon_cond p hp l W j]
  rw [← Category.assoc]
  erw [hlz]

/-- The étale neighbourhood at a stage of the limit. -/
def stageN (j : Over l) : Nbhd (s' ≫ p) :=
  mkN (stageObj l W j) (lz ≫ stπ l W j) (stageN_cond p hp s' l W lz hlz j)

/-- The comparison morphism from the neighbourhood of the limit to the base change of a stage. -/
def canonN (j : Over l) :
    mkN (limObj (c := c) l W) lz hlz ⟶ (bcN p s').obj (stageN p hp s' l W lz hlz j) :=
  mkNHom (canon p hp l W j) (by
    change lz ≫ (canon p hp l W j).left = ((bcN p s').obj (stageN p hp s' l W lz hlz j)).2.left
    apply pullback.hom_ext
    · rw [Category.assoc, canon_left_fst]
      exact (bcNpt_fst p s' (stageN p hp s' l W lz hlz j)).symm
    · rw [Category.assoc, canon_left_snd]
      exact hlz.trans (bcNpt_snd p s' (stageN p hp s' l W lz hlz j)).symm)

lemma rho_stageN (j : Over l) (t : Γ((stageObj l W j).left, ⊤)) :
    rho p s' (colimit.ι (shDiagram (s' ≫ p)) (op (stageN p hp s' l W lz hlz j)) t) =
      colimit.ι (shDiagram s') (op (mkN (limObj (c := c) l W) lz hlz)) ((stπ l W j).appTop t) := by
  have h1 := ConcreteCategory.congr_hom (ι_rho p s' (stageN p hp s' l W lz hlz j)) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  rw [h1]
  refine (germ_eq (canonN p hp s' l W lz hlz j) _).symm.trans ?_
  congr 1
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
  exact congrArg (fun m ↦ (Scheme.Hom.appTop m).hom t) (canon_left_fst p hp l W j)

omit [IsAffine W.left] in
lemma isAffine_stage [IsAffine W.left] (j : Over l) : IsAffine ((stageD l W).obj j) := by
  change IsAffine (pullback W.hom ((Ed E).map j.hom))
  have : IsAffine ((Ed E).obj j.left) := inferInstanceAs (IsAffine (E.obj j.left).left)
  have : IsAffine ((Ed E).obj l) := inferInstanceAs (IsAffine (E.obj l).left)
  infer_instance

end WeilConjectures.TraceFormula.Proj


