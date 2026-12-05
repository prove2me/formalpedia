-- Prove2me | Definitions.hex_08.hex_5c.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessCoverAffineHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:22:00.419263+00:00
-- url     : https://prove2.me/theorems/085cc67d-a048-5053-9bae-73fd96f06b08
-- title:
--   The twisted frame is compatible with the descent data
-- statement:
--   Two maps into $\operatorname{Spec}(S\otimes_R$ `Cf`$)$ with the same composite to `Cf` give the same restriction of `zS` (`zS_compat`, from the cocycle identity `pair_add_hf`). Companion of `FinitenessCoverAffine` holding these two proofs.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_fb.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_gind_add_hind
import Definitions.hex_13.hex_7b.Def_WeilConjectures_TraceFormula_FinitenessCoverAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The twisted frame is compatible with the descent data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S]
  {x : M₀ →+ Γs L (obj θ S)}

variable [Module.FaithfullyFlat R S]

lemma pair_add_hf (hx : IsFrame x) {Y : Z.Etale} (a b : Y ⟶ obj θ (S ⊗[R] Cf hx))
    (hab : a ≫ pf hx = b ≫ pf hx) :
    lcComap (pairHom (b ≫ qf hx) (a ≫ qf hx)) (gFunF hx (inl R S) (inr R S)) +
      lcComap a (hf hx) = lcComap b (hf hx) := by
  refine LocallyConstant.ext fun y₀ ↦ ?_
  let c := pairHom (b ≫ qf hx) (a ≫ qf hx)
  let K := Y.left.residueField y₀
  let ρa : S ⊗[R] Cf hx →+* K := ptMap a.left y₀
  let ρb : S ⊗[R] Cf hx →+* K := ptMap b.left y₀
  let σ : S ⊗[R] S →+* K := ptMap c.left y₀
  have hφ : ∀ t : Cf hx, ρa (1 ⊗ₜ t) = ρb (1 ⊗ₜ t) := by
    intro t
    have e1 := ptMap_comp_Spec_map a.left (CommRingCat.ofHom (incRf hx).toRingHom) y₀
    have e2 := ptMap_comp_Spec_map b.left (CommRingCat.ofHom (incRf hx).toRingHom) y₀
    have hl : a.left ≫ Spec.map (CommRingCat.ofHom (incRf hx).toRingHom) =
        b.left ≫ Spec.map (CommRingCat.ofHom (incRf hx).toRingHom) := congrArg (fun k ↦ k.left) hab
    rw [hl] at e1
    exact DFunLike.congr_fun (e1.symm.trans e2) t
  have hσ : ∀ (k : Y ⟶ obj θ S) (φ : S →ₐ[R] S ⊗[R] S), c ≫ homOf θ φ = k →
      ∀ t : S, σ (φ t) = ptMap k.left y₀ t := by
    intro k φ hk t
    have e1 := ptMap_comp_Spec_map c.left (CommRingCat.ofHom φ.toRingHom) y₀
    have hl : c.left ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = k.left :=
      congrArg (fun k ↦ k.left) hk
    rw [hl] at e1
    exact (DFunLike.congr_fun e1 t).symm
  have hq : ∀ (k : Y ⟶ obj θ (S ⊗[R] Cf hx)) (t : S),
      ptMap (k ≫ qf hx).left y₀ t = ptMap k.left y₀ (t ⊗ₜ 1) := by
    intro k t
    exact DFunLike.congr_fun (ptMap_comp_Spec_map k.left
      (CommRingCat.ofHom (incLf hx).toRingHom) y₀) t
  have hσ₁ : ∀ t : S, σ (t ⊗ₜ 1) = ρb (t ⊗ₜ 1) := fun t ↦
    (hσ (b ≫ qf hx) (inl R S) (pairHom_inl _ _) t).trans (hq b t)
  have hσ₂ : ∀ t : S, σ (1 ⊗ₜ t) = ρa (t ⊗ₜ 1) := fun t ↦
    (hσ (a ≫ qf hx) (inr R S) (pairHom_inr _ _) t).trans (hq a t)
  have hmain := gind_add_hind (cocycleF hx) ρa ρb σ hφ hσ₁ hσ₂
  have vd : gFunF hx (inl R S) (inr R S) (c.left y₀) = gindG (cocycleF hx) σ :=
    idemOf_apply_eq_idx' (gFunF hx (inl R S) (inr R S)) c.left y₀
  change gFunF hx (inl R S) (inr R S) (c.left y₀) + hf hx (a.left y₀) = hf hx (b.left y₀)
  rw [vd, hf_apply, hf_apply]
  exact hmain

lemma zS_compat (hx : IsFrame x) {Y : Z.Etale} (a b : Y ⟶ obj θ (S ⊗[R] Cf hx))
    (hab : a ≫ pf hx = b ≫ pf hx) : frRes (zS hx) a = frRes (zS hx) b := by
  have h1 := frRes_zS hx a
  have h2 := frRes_zS hx b
  have h3 := frSmul_pair hx a b
  have h4 := pair_add_hf hx a b hab
  rw [h1, h2, ← h3, frSmul_add, h4]

end WeilConjectures.TraceFormula.Finiteness


