-- Prove2me | Definitions.hex_8a.hex_9f.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjLin
-- name    : WeilConjectures_TraceFormula_CorollaryNoetherProjLin
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:38:02.774792+00:00
-- url     : https://prove2.me/theorems/8a9f5f5f-a877-5e90-bc6e-ab0cd97df75d
-- title:
--   Linear projections of a scheme mapped to projective space
-- statement:
--   Let $a:Y\to\mathbb P^N_R$ and $w:\{0..m\}\times\{0..N\}\to R$ (linear forms $w_i$). With `VA k` $=a^{-1}(D_+(x_k))$, `cA k j` the coordinates $x_j/x_k$ pulled back, and `dA k i` $=\sum_jw_{ij}\,x_j/x_k$:
--   - if the loci $a^{-1}(D(w_i))$ cover $Y$, `projLin a hw` $:Y\to\mathbb P^m_R$ is the linear projection $y\mapsto[w_0(a(y)):\dots:w_m(a(y))]$, glued from the charts;
--   - `projLin_π`: it lies over $\operatorname{Spec}R$; `preimage_projLin`: the preimage of $D_+(x_i)$ is $a^{-1}(D(w_i))$;
--   - `isAffineHom_projLin`, `isFinite_projLin`: it is affine (resp. finite) when $a$ is.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_57.Def_WeilConjectures_TraceFormula_ProjMuFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Linear projections of a scheme mapped to projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.TraceFormula.NoetherProj

open WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] {N m : ℕ} {Y : Scheme.{0}} (a : Y ⟶ PS R N)
  (w : Fin (m + 1) → Fin (N + 1) → R)

/-- Preimage under `a` of the standard open `D₊(x_k)` of projective space. -/
abbrev VA (k : Fin (N + 1)) : Y.Opens := a ⁻¹ᵁ DX R N k

/-- The coordinate `x_j / x_k` pulled back to `VA k`. -/
abbrev cA (k j : Fin (N + 1)) : Γ(Y, VA a k) := a.appLE (DX R N k) (VA a k) le_rfl (rX R N k j)

lemma describes_cA (k : Fin (N + 1)) : Describes a (VA a k) (cA a k) :=
  Describes.of_le a k le_rfl

/-- The linear form `Σ_j w_{ij} x_j / x_k` on `VA k`. -/
abbrev dA (k : Fin (N + 1)) (i : Fin (m + 1)) : Γ(Y, VA a k) :=
  ∑ j, pullR (a ≫ ProjSpace.π R N) (VA a k) (w i j) * cA a k j

lemma basicOpen_dA (k : Fin (N + 1)) (i : Fin (m + 1)) :
    Y.basicOpen (dA a w k i) = a ⁻¹ᵁ DL (w i) ⊓ VA a k :=
  ((describes_cA a k).preimage_DL (w i)).symm

lemma iSup_VA : ⨆ k, VA a k = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_DX]
  rfl

variable {w} (hw : ⨆ i, a ⁻¹ᵁ DL (w i) = ⊤)

include hw in
lemma iSup_basicOpen_dA (k : Fin (N + 1)) : ⨆ i, Y.basicOpen (dA a w k i) = VA a k := by
  simp_rw [basicOpen_dA]
  rw [← iSup_inf_eq, hw, top_inf_eq]

lemma dA_compat (k k' : Fin (N + 1)) : ∃ u : Γ(Y, VA a k ⊓ VA a k'), IsUnit u ∧ ∀ i,
    resT inf_le_left (dA a w k i) = u * resT inf_le_right (dA a w k' i) := by
  have hd := describes_cA a k
  have hW : VA a k ⊓ VA a k' ≤ Y.basicOpen (cA a k k') := by
    rw [← hd.preimage k', inf_comm]
  refine ⟨resT inf_le_left (cA a k k'), isUnit_resT_basicOpen (cA a k k') hW, fun i ↦ ?_⟩
  have hc : ∀ j, resT inf_le_left (cA a k j) =
      resT inf_le_left (cA a k k') * resT inf_le_right (cA a k' j) := by
    intro j
    have e := hd.ratio_eq k' j hW
    rw [← e, mul_comm]
    congr 1
    exact (appLE_resT a _ inf_le_right _).symm
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, resT_pullR, resT_pullR, hc]
  ring

/-- The linear projection `Y ⟶ ℙ^m_R` given by the forms `w_i`, defined where they do not all vanish. -/
def projLin : Y ⟶ PS R m :=
  gluePN (a ≫ ProjSpace.π R N) (VA a) (iSup_VA a) (dA a w) (iSup_basicOpen_dA a hw)
    (dA_compat a)

lemma projLin_π : projLin a hw ≫ ProjSpace.π R m = a ≫ ProjSpace.π R N :=
  gluePN_π _ _ _ _ _ _

theorem preimage_projLin (i : Fin (m + 1)) : projLin a hw ⁻¹ᵁ DX R m i = a ⁻¹ᵁ DL (w i) := by
  have hk : ∀ k, projLin a hw ⁻¹ᵁ DX R m i ⊓ VA a k = a ⁻¹ᵁ DL (w i) ⊓ VA a k := fun k ↦ by
    exact ((describes_gluePN (a ≫ ProjSpace.π R N) (VA a) (iSup_VA a) (dA a w)
      (iSup_basicOpen_dA a hw) (dA_compat a) k).preimage i).trans (basicOpen_dA a w k i)
  calc projLin a hw ⁻¹ᵁ DX R m i = projLin a hw ⁻¹ᵁ DX R m i ⊓ ⨆ k, VA a k := by
        rw [iSup_VA, inf_top_eq]
    _ = ⨆ k, projLin a hw ⁻¹ᵁ DX R m i ⊓ VA a k := inf_iSup_eq _ _
    _ = ⨆ k, a ⁻¹ᵁ DL (w i) ⊓ VA a k := by simp_rw [hk]
    _ = a ⁻¹ᵁ DL (w i) := by rw [← inf_iSup_eq, iSup_VA, inf_top_eq]

theorem isAffineHom_projLin [IsAffineHom a] : IsAffineHom (projLin a hw) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro z
  have hz : z ∈ ⨆ i, DX R m i := by rw [iSup_DX]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
  refine ⟨DX R m i, hi, Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R m i) one_pos, ?_⟩
  rw [preimage_projLin]
  exact (isAffineOpen_DL (w i)).preimage a

theorem isFinite_projLin [IsFinite a] : IsFinite (projLin a hw) := by
  have : IsAffineHom (projLin a hw) := isAffineHom_projLin a hw
  have : IsProper (projLin a hw ≫ ProjSpace.π R m) := by
    rw [projLin_π]
    infer_instance
  have : IsProper (projLin a hw) := IsProper.of_comp _ (ProjSpace.π R m)
  exact IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩

end WeilConjectures.TraceFormula.NoetherProj


