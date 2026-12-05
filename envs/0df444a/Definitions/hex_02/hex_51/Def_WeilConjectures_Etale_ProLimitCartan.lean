-- Prove2me | Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan
-- name    : WeilConjectures_Etale_ProLimitCartan
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:38.373158+00:00
-- url     : https://prove2.me/theorems/02517e78-8e83-5320-a051-6f73aad2407b
-- title:
--   Descended étale objects over a limit and Cartan data
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map.
--   - `rebase b V`: base change of an étale $E_i$-scheme $V$ along a transition map $b:m\to i$; `rebaseHom`, `rebaseInv`, `rebaseIso`: the two induced étale $X_\infty$-schemes agree; `rebaseDesc` transports descended morphisms.
--   - `descB c`: étale $X_\infty$-objects of the form $V\times_{E_m}X_\infty$ with $V$ quasi-compact quasi-separated; `descCov p U`: finite families covering $U$ whose Čech nerves decompose into such objects. Rebased objects are quasi-compact and quasi-separated (instances).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bd.hex_bf.Def_WeilConjectures_Etale_ProLimitCech

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descended étale objects over a limit and Cartan data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Rebase

variable {i m : I} (b : m ⟶ i) (V : (E.obj i).left.Etale)

/-- Base change of an étale object along a transition map of the system. -/
abbrev rebase : (E.obj m).left.Etale := (smallEtaleBaseChange ((Ed E).map b)).obj V

lemma rebaseHom_cond :
    (pullback.fst (rebase b V).hom (c.π.app m) ≫ pullback.fst V.hom ((Ed E).map b)) ≫ V.hom =
      pullback.snd (rebase b V).hom (c.π.app m) ≫ c.π.app i := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  have h : pullback.fst (rebase b V).hom (c.π.app m) ≫ pullback.snd V.hom ((Ed E).map b) =
      pullback.snd (rebase b V).hom (c.π.app m) ≫ c.π.app m := pullback.condition
  rw [h, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) (c.w b)

/-- The comparison map from the rebased object over the limit. -/
def rebaseHom : (limObj (c := c) m (rebase b V)).left ⟶ (limObj (c := c) i V).left :=
  pullback.lift _ _ (rebaseHom_cond b V)

lemma rebaseInv_cond₁ :
    pullback.fst V.hom (c.π.app i) ≫ V.hom =
      (pullback.snd V.hom (c.π.app i) ≫ c.π.app m) ≫ (Ed E).map b := by
  rw [pullback.condition, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) (c.w b).symm

/-- The inverse comparison map to the rebased object over the limit. -/
def rebaseInv : (limObj (c := c) i V).left ⟶ (limObj (c := c) m (rebase b V)).left :=
  pullback.lift (pullback.lift _ _ (rebaseInv_cond₁ b V)) (pullback.snd _ _) (pullback.lift_snd _ _ _)

lemma rebaseHom_fst : rebaseHom b V ≫ pullback.fst _ _ =
    pullback.fst (rebase b V).hom (c.π.app m) ≫ pullback.fst V.hom ((Ed E).map b) :=
  pullback.lift_fst _ _ _

lemma rebaseHom_snd : rebaseHom b V ≫ pullback.snd _ _ =
    pullback.snd (rebase b V).hom (c.π.app m) :=
  pullback.lift_snd _ _ _

lemma rebaseInv_fst_fst : rebaseInv b V ≫ pullback.fst (rebase b V).hom (c.π.app m) ≫
    pullback.fst V.hom ((Ed E).map b) = pullback.fst V.hom (c.π.app i) := by
  rw [← Category.assoc, rebaseInv, pullback.lift_fst, pullback.lift_fst]

lemma rebaseInv_fst_snd : rebaseInv b V ≫ pullback.fst (rebase b V).hom (c.π.app m) ≫
    pullback.snd V.hom ((Ed E).map b) = pullback.snd V.hom (c.π.app i) ≫ c.π.app m := by
  rw [← Category.assoc, rebaseInv, pullback.lift_fst, pullback.lift_snd]

lemma rebaseInv_snd : rebaseInv b V ≫ pullback.snd (rebase b V).hom (c.π.app m) =
    pullback.snd V.hom (c.π.app i) := by
  rw [rebaseInv, pullback.lift_snd]

/-- Rebasing does not change the induced étale object over the limit. -/
def rebaseIso : limObj (c := c) m (rebase b V) ≅ limObj (c := c) i V where
  hom := MorphismProperty.Over.homMk (rebaseHom b V) (rebaseHom_snd b V) trivial
  inv := MorphismProperty.Over.homMk (rebaseInv b V) (rebaseInv_snd b V) trivial
  hom_inv_id := by
    apply MorphismProperty.Over.Hom.ext
    change rebaseHom b V ≫ rebaseInv b V = 𝟙 _
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, rebaseInv_fst_fst, rebaseHom_fst, Category.id_comp]
      · rw [Category.assoc, Category.assoc, rebaseInv_fst_snd, ← Category.assoc, rebaseHom_snd,
          Category.id_comp]
        exact pullback.condition.symm
    · rw [Category.assoc, rebaseInv_snd, rebaseHom_snd, Category.id_comp]
  inv_hom_id := by
    apply MorphismProperty.Over.Hom.ext
    change rebaseInv b V ≫ rebaseHom b V = 𝟙 _
    apply pullback.hom_ext
    · rw [Category.assoc, rebaseHom_fst, rebaseInv_fst_fst, Category.id_comp]
    · rw [Category.assoc, rebaseHom_snd, rebaseInv_snd, Category.id_comp]

lemma rebaseIso_hom_left : (rebaseIso (c := c) b V).hom.left = rebaseHom b V := rfl

variable {k : I} {a : k ⟶ i} {V' : (E.obj k).left.Etale} (d : DescHom a V' V) (b' : m ⟶ k)
  (h : b' ≫ a = b)

include h in
lemma rebaseDesc_cond :
    (pullback.fst V'.hom ((Ed E).map b') ≫ d.ψ) ≫ V.hom =
      pullback.snd V'.hom ((Ed E).map b') ≫ (Ed E).map b := by
  rw [Category.assoc, d.w, ← Category.assoc, pullback.condition, Category.assoc, ← Functor.map_comp,
    h]

/-- The rebased version of a descended morphism. -/
def rebaseDesc : rebase b' V' ⟶ rebase b V :=
  MorphismProperty.Over.homMk (pullback.lift _ _ (rebaseDesc_cond b V d b' h))
    (pullback.lift_snd _ _ _) trivial

lemma rebaseDesc_left_fst : (rebaseDesc b V d b' h).left ≫ pullback.fst _ _ =
    pullback.fst V'.hom ((Ed E).map b') ≫ d.ψ := pullback.lift_fst _ _ _

lemma rebase_comm :
    (smallEtaleBaseChange (c.π.app m)).map (rebaseDesc b V d b' h) ≫ (rebaseIso b V).hom =
      (rebaseIso b' V').hom ≫ descLim (c := c) d := by
  apply MorphismProperty.Over.Hom.ext
  rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, rebaseIso_hom_left,
    rebaseIso_hom_left]
  have h1 : ((smallEtaleBaseChange (c.π.app m)).map (rebaseDesc b V d b' h)).left ≫
      pullback.fst (rebase b V).hom (c.π.app m) =
        pullback.fst (rebase b' V').hom (c.π.app m) ≫ (rebaseDesc b V d b' h).left :=
    bc_map_fst _ _
  have h2 : ((smallEtaleBaseChange (c.π.app m)).map (rebaseDesc b V d b' h)).left ≫
      pullback.snd (rebase b V).hom (c.π.app m) = pullback.snd (rebase b' V').hom (c.π.app m) :=
    bc_map_snd _ _
  have h3 : (descLim (c := c) d).left ≫ pullback.fst V.hom (c.π.app i) =
      pullback.fst V'.hom (c.π.app k) ≫ d.ψ := descLim_left_fst d
  have h4 : (descLim (c := c) d).left ≫ pullback.snd V.hom (c.π.app i) =
      pullback.snd V'.hom (c.π.app k) := descLim_left_snd d
  apply pullback.hom_ext
  · rw [Category.assoc, rebaseHom_fst, ← Category.assoc, h1, Category.assoc, rebaseDesc_left_fst,
      Category.assoc, h3, ← Category.assoc (rebaseHom b' V'), rebaseHom_fst, Category.assoc]
  · rw [Category.assoc, rebaseHom_snd, h2, Category.assoc, h4, rebaseHom_snd]

end Rebase

section CartanSec

open Cech

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

variable (c) in

/-- Étale objects over the limit descended from quasi-compact quasi-separated stages. -/
def descB : Set c.pt.Etale :=
  {U | ∃ (m : I) (W : (E.obj m).left.Etale), qcqsProp _ W ∧ U = limObj (c := c) m W}

/-- Finite covering families by descended objects with decomposable Čech nerves. -/
def descCov (U : c.pt.Etale) : Set (Family.{u + 1} U) :=
  {𝒰 | Sieve.ofArrows 𝒰.V 𝒰.π ∈ Scheme.smallEtaleTopology c.pt U ∧
    (∀ (n : ℕ) (σ : Fin (n + 1) → 𝒰.ι), Decomp (Scheme.smallEtaleTopology c.pt) (descB c) (nerve 𝒰 σ)) ∧
    ∀ G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}, Injective G →
      CechAcyclic 𝒰 (sheafify (Scheme.smallEtaleTopology c.pt) (lanP p G))}

lemma decomp_of_iso {𝔅 : Set c.pt.Etale} {N W : c.pt.Etale} (e : W ≅ N) (hW : W ∈ 𝔅) :
    Decomp (Scheme.smallEtaleTopology c.pt) 𝔅 N := by
  refine ⟨PUnit, fun _ ↦ W, fun _ ↦ e.hom, fun _ ↦ hW, fun H ↦ ⟨fun s t hst ↦ ?_, fun g ↦ ?_⟩⟩
  · have h := congrArg (H.obj.map e.inv.op) (congr_fun hst PUnit.unit)
    simp only at h
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, e.inv_hom_id, op_id] at h
    simpa using h
  · refine ⟨H.obj.map e.inv.op (g PUnit.unit), funext fun _ ↦ ?_⟩
    simp only
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e.hom_inv_id, op_id]
    simp

/-- Rebased objects are quasi-compact. Registered as an instance. -/
instance compactSpace_rebase {i m : I} (b : m ⟶ i) (V : (E.obj i).left.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] : CompactSpace (rebase b V).left :=
  compactSpace_stage i V (Over.mk b)

/-- Rebased objects are quasi-separated. Registered as an instance. -/
instance quasiSeparatedSpace_rebase {i m : I} (b : m ⟶ i) (V : (E.obj i).left.Etale)
    [CompactSpace V.left] [QuasiSeparatedSpace V.left] : QuasiSeparatedSpace (rebase b V).left :=
  quasiSeparatedSpace_stage i V (Over.mk b)

end CartanSec

end WeilConjectures.Etale.ProLim


