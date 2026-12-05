-- Prove2me | Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_CurveDivisors
-- name    : WeilConjectures_Etale_CurveDivisors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:35.000878+00:00
-- url     : https://prove2.me/theorems/1d9777e3-e563-58b6-b636-6ffa80dfb78c
-- title:
--   Global sections of the étale divisor sheaf of a smooth curve are finitely supported functions on rational points
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$. The étale divisor sheaf `Dq c` assigns to an étale $X$-scheme $W$ the integer-valued functions on the $k$-points of $W$ lying over sections of $c$ whose restrictions to quasi-compact étale objects have finite support.
--   - Over a chart, or over a quasi-compact étale object, the fibres of the induced map on such points are finite (`finite_chart_fibre`, `finite_fibre`, for $k$ separably closed).
--   - Every finitely supported function on the $k$-rational points of $X$ is a global section (`finsupp_mem_Dsub`), and, $X$ quasi-compact, every global section has finite support (`finite_support_global`).
--   - `globalDivEquiv c`: for $k$ separably closed and $X$ quasi-compact, the global sections of `Dq c` are isomorphic, as an abelian group, to $\mathbb Z^{(X(k))}$, the finitely supported functions on the sections $\operatorname{Spec}k\to X$ of $c$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_d0.Def_WeilConjectures_Etale_CurveGlobal
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the étale divisor sheaf of a smooth curve are finitely supported functions on rational points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] ChartData.alg

lemma finite_chart_fibre (d : ChartData X) (m : d.obj ⟶ termObj X)
    (x : (etalePt (kPts c)).obj (termObj X)) :
    {l : (etalePt (kPts c)).obj d.obj | (etalePt (kPts c)).map m l = x}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty
    {l : (etalePt (kPts c)).obj d.obj | (etalePt (kPts c)).map m l = x} with h | ⟨l₀, hl₀⟩
  · rw [h]
    exact Set.finite_empty
  have hm' : m.left = d.obj.hom := by
    have := MorphismProperty.Over.w m
    change m.left ≫ 𝟙 X = d.obj.hom at this
    exact (Category.comp_id _).symm.trans this
  have hm : ∀ l : (etalePt (kPts c)).obj d.obj, (l.1 ≫ m.left) = l.1 ≫ d.obj.hom := fun l ↦
    congrArg (l.1 ≫ ·) hm'

  have hρ : ∀ l ∈ {l : (etalePt (kPts c)).obj d.obj | (etalePt (kPts c)).map m l = x},
      d.φ ≫ Spec.preimage l.1 = d.φ ≫ Spec.preimage l₀.1 := fun l hl ↦ by
    apply Spec.map_injective
    haveI := d.hU.isOpenImmersion_fromSpec
    apply (cancel_mono d.hU.fromSpec).1
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
      Category.assoc]
    change l.1 ≫ d.obj.hom = l₀.1 ≫ d.obj.hom
    rw [← hm, ← hm]
    exact (congrArg Subtype.val hl).trans (congrArg Subtype.val hl₀).symm
  let p : Ideal Γ(X, d.U) := RingHom.ker (d.φ ≫ Spec.preimage l₀.1).hom
  have := d.hφ
  have : Algebra.Etale Γ(X, d.U) d.B := d.hφ
  have hfin := Algebra.QuasiFinite.finite_primesOver (R := Γ(X, d.U)) (S := d.B) p
  refine (hfin.preimage (f := fun l ↦ d.ptIdeal l.1)
    (fun a _ b _ hab ↦ d.ptIdeal_injective (c := c) hab)).subset
    fun l hl ↦ ?_
  refine ⟨inferInstance, ⟨?_⟩⟩
  change p = Ideal.comap (algebraMap Γ(X, d.U) d.B) (RingHom.ker (Spec.preimage l.1).hom)
  rw [RingHom.comap_ker]
  change RingHom.ker (d.φ ≫ Spec.preimage l₀.1).hom = RingHom.ker (d.φ ≫ Spec.preimage l.1).hom
  rw [hρ l hl]

variable [IsSepClosed k]

include c in

lemma finite_fibre (W : X.Etale) (hW : W ∈ @qcObj X) (h : W ⟶ termObj X)
    (x : (etalePt (kPts c)).obj (termObj X)) :
    {w : (etalePt (kPts c)).obj W | (etalePt (kPts c)).map h w = x}.Finite := by
  classical
  have := isLocallyNoetherian_of_curve c
  have hP := pointData_etale (P := kPts c) (X := X)
  have := chartIncl_isCoverDense c
  have hcov := (chartIncl X).is_cover_of_isCoverDense (Scheme.smallEtaleTopology X) W
  obtain ⟨ι, hι, Wj, fj, hWj, hfj, hcovj⟩ := hP.refine W hW _ hcov
  let S := fun j ↦ (hfj j).some
  have hsub : {w : (etalePt (kPts c)).obj W | (etalePt (kPts c)).map h w = x} ⊆
      ⋃ j, (etalePt (kPts c)).map (S j).map ''
        {l : (etalePt (kPts c)).obj (S j).obj.obj |
          (etalePt (kPts c)).map ((S j).map ≫ h) l = x} := by
    intro w hw
    obtain ⟨W'', f'', hf'', w'', rfl⟩ := hP.jointly _ hcovj w
    obtain ⟨_, a, _, ⟨j⟩, rfl⟩ := hf''
    have hl : (etalePt (kPts c)).map (S j).map
        ((etalePt (kPts c)).map (S j).lift ((etalePt (kPts c)).map a w'')) =
          (etalePt (kPts c)).map (a ≫ fj j) w'' := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, (S j).fac]
    refine Set.mem_iUnion.2 ⟨j, _, ?_, hl⟩
    change (etalePt (kPts c)).map ((S j).map ≫ h) _ = x
    rw [Functor.map_comp_apply, hl]
    exact hw
  exact Set.Finite.subset (Set.finite_iUnion fun j ↦ Set.Finite.image _
    (finite_chart_fibre c (S j).obj ((S j).map ≫ h) x)) hsub

include c in
lemma finsupp_mem_Dsub (F : (etalePt (kPts c)).obj (termObj X) →₀ ℤ) :
    (F : (etalePt (kPts c)).obj (termObj X) → ℤ) ∈
      Cech.Dsub (etalePt (kPts c)) (@qcObj X) (termObj X) := by
  classical
  intro W h hW
  refine Set.Finite.subset (Set.Finite.biUnion F.support.finite_toSet
    fun x _ ↦ finite_fibre c W hW h x) fun w hw ↦ ?_
  exact Set.mem_biUnion (x := (etalePt (kPts c)).map h w)
    (F.mem_support_iff.2 hw) rfl

variable [CompactSpace X]

include c in
lemma finite_support_global (φ : ToType ((Dq c).obj.obj (op (termObj X)))) :
    (Function.support (Cech.val φ)).Finite := by
  have := φ.down.2 (termObj X) (𝟙 _) (show CompactSpace X from inferInstance)
  convert this using 2
  funext x
  simp

/-- Global sections of the divisor sheaf are the finitely supported integer functions on the rational points of `X`. -/
def globalDivEquiv :
    ToType ((Dq c).obj.obj (op (termObj X))) ≃+ ((etalePt (kPts c)).obj (termObj X) →₀ ℤ) where
  toFun φ := Finsupp.ofSupportFinite (Cech.val φ) (finite_support_global c φ)
  invFun F := Cech.mkD F (finsupp_mem_Dsub c F)
  left_inv φ := Cech.val_injective (by ext x; rfl)
  right_inv F := Finsupp.ext fun x ↦ rfl
  map_add' φ ψ := Finsupp.ext fun x ↦ rfl

lemma globalDivEquiv_apply (φ : ToType ((Dq c).obj.obj (op (termObj X))))
    (x : (etalePt (kPts c)).obj (termObj X)) : globalDivEquiv c φ x = Cech.val φ x :=
  rfl

end WeilConjectures.Etale


