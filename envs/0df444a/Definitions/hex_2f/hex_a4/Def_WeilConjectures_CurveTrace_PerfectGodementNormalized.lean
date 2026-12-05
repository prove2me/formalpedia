-- Prove2me | Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
-- name    : WeilConjectures_CurveTrace_PerfectGodementNormalized
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:14.410038+00:00
-- url     : https://prove2.me/theorems/2fa48c6b-f8ba-58d5-bcb0-488f8f144f7d
-- title:
--   The normalized Godement resolution
-- statement:
--   - In an abelian category, exactness is preserved by an epimorphism before and a monomorphism after.
--   - `termFunctor X q`: the Godement step of the $q$-th iterated quotient; `boundary X q`: projection to the next quotient followed by its unit, with square zero.
--   - `complex X F`, `complexFunctor X`: the resulting complex; its terms are killed by $n$ when $F$ is, acyclic for global sections, and it is exact in positive degrees.
--   - `augmentation X F`: $F\to$ `complex X F`, the kernel of the first differential (`augmentation_kernel`) and a quasi-isomorphism (`augmentation_quasiIso`).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The normalized Godement resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Functor

namespace WeilConjectures.CurveTrace

theorem exact_epi_mono_factors {C : Type*} [Category* C] [Abelian C]
    {A B D E F : C} (p : A ⟶ B) (f : B ⟶ D) (g : D ⟶ E) (i : E ⟶ F)
    [Epi p] [Mono i] (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (p ≫ f) (g ≫ i) (by simp [Category.assoc, reassoc_of% w])).Exact := by
  let S := ShortComplex.mk f g w
  let T := ShortComplex.mk (p ≫ f) g (by simp [Category.assoc, w])
  let U := ShortComplex.mk (p ≫ f) (g ≫ i) (by simp [Category.assoc, reassoc_of% w])
  let a : T ⟶ S :=
    { τ₁ := p
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [S, T]
      comm₂₃ := by simp [S, T] }
  have ha : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).2 h
  let b : T ⟶ U :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := i
      comm₁₂ := by simp [T, U]
      comm₂₃ := by simp [T, U] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).1 ha

end WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- The `q`-th term of the Godement resolution as a functor. -/
abbrev termFunctor (q : ℕ) := quotientIter X q ⋙ step X

/-- The differential of the Godement resolution. -/
def boundary (q : ℕ) : termFunctor X q ⟶ termFunctor X (q + 1) := by
  rw [termFunctor, termFunctor, quotientIter]
  exact whiskerLeft (quotientIter X q) (quotientProjection X) ≫
    whiskerLeft (quotientIter X q ⋙ quotient X) (unit X)

@[simp] theorem boundary_app (q : ℕ) (F : SmallEtaleAbelianSheaf X) :
    (boundary X q).app F =
      (quotientProjection X).app ((quotientIter X q).obj F) ≫
        (unit X).app ((quotientIter X (q + 1)).obj F) := by
  unfold boundary
  rfl

theorem boundary_sq (q : ℕ) (F : SmallEtaleAbelianSheaf X) :
    (boundary X q).app F ≫ (boundary X (q + 1)).app F = 0 := by
  simp only [boundary_app, Category.assoc]
  change _ ≫ (unit X).app _ ≫ cokernel.π ((unit X).app _) ≫ _ = 0
  simp

/-- The normalized Godement resolution of a sheaf. -/
def complex (F : SmallEtaleAbelianSheaf X) : CochainComplex (SmallEtaleAbelianSheaf X) ℕ :=
  CochainComplex.of (fun q => (termFunctor X q).obj F)
    (fun q => (boundary X q).app F) (fun q => boundary_sq X q F)

/-- The normalized Godement resolution as a functor. -/
def complexFunctor : SmallEtaleAbelianSheaf X ⥤
    CochainComplex (SmallEtaleAbelianSheaf X) ℕ where
  obj := complex X
  map f := CochainComplex.ofHom (fun q => (termFunctor X q).map f) (by
    intro q
    simp only [complex, CochainComplex.of_d]
    exact (boundary X q).naturality f)
  map_id F := by ext q : 1; exact (termFunctor X q).map_id F
  map_comp f g := by ext q : 1; exact (termFunctor X q).map_comp f g

theorem term_killed (n : ℕ) (F : SmallEtaleAbelianSheaf X) (hF : n • 𝟙 F = 0) (q : ℕ) :
    n • 𝟙 ((complex X F).X q) = 0 :=
  TorsionActions.mapKilled (termFunctor X q) n F hF

theorem term_acyclic (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Abelian.IsExtAcyclic (integralSheaf X) ((complex X F).X q) :=
  step_extAcyclic X ((quotientIter X q).obj F)

theorem exactAt_succ (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    (complex X F).ExactAt (q + 1) := by
  let (H : SmallEtaleAbelianSheaf X) : Epi ((quotientProjection X).app H) :=
    inferInstanceAs (Epi (cokernel.π ((unit X).app H)))
  rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 1 + 1) (by simp) (by simp)]
  change (ShortComplex.mk _ _ _).Exact
  simp only [complex, CochainComplex.of_d, boundary_app]
  exact exact_epi_mono_factors
    ((quotientProjection X).app ((quotientIter X q).obj F))
    ((unit X).app ((quotientIter X (q + 1)).obj F))
    ((quotientProjection X).app ((quotientIter X (q + 1)).obj F))
    ((unit X).app ((quotientIter X (q + 1 + 1)).obj F))
    (cokernel.condition _) (shortExact X _).exact

theorem unit_boundary (F : SmallEtaleAbelianSheaf X) :
    (unit X).app F ≫ (complex X F).d 0 1 = 0 := by
  simp [complex, CochainComplex.of.d, boundary_app, quotientIter, quotientProjection]

/-- The augmentation from a sheaf to its Godement resolution. -/
def augmentation (F : SmallEtaleAbelianSheaf X) :
    (CochainComplex.single₀ (SmallEtaleAbelianSheaf X)).obj F ⟶ complex X F :=
  (CochainComplex.fromSingle₀Equiv _ F).symm ⟨(unit X).app F, unit_boundary X F⟩

@[simp] theorem augmentation_zero (F : SmallEtaleAbelianSheaf X) :
    (augmentation X F).f 0 = (unit X).app F := by
  simp [augmentation]

/-- The augmentation is the kernel of the first differential. -/
def augmentation_kernel (F : SmallEtaleAbelianSheaf X) :
    IsLimit (KernelFork.ofι ((unit X).app F) (unit_boundary X F)) := by
  exact isKernelCompMono (shortExact X F).exact.fIsKernel
    ((unit X).app ((quotient X).obj F)) (by
      simp [complex, CochainComplex.of.d, boundary_app, quotientIter, quotientProjection])

/-- The augmentation is a quasi-isomorphism. Registered as an instance. -/
instance augmentation_quasiIso (F : SmallEtaleAbelianSheaf X) :
    QuasiIso (augmentation X F) := by
  rw [quasiIso_iff]
  intro q
  cases q with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff,
      ShortComplex.quasiIso_iff_isIso_liftCycles _ (by simp) (by simp) (by simp)]
    let S := (complex X F).sc' 0 0 1
    have heq : S.liftCycles ((unit X).app F) (unit_boundary X F) =
        (S.isoCyclesOfIsLimit (augmentation_kernel X F)).hom := by
      apply (cancel_mono S.iCycles).1
      simp
    change IsIso (S.liftCycles ((unit X).app F) (unit_boundary X F))
    rw [heq]
    infer_instance
  | succ q =>
    exact (quasiIsoAt_iff_exactAt _ _
      (CochainComplex.exactAt_succ_single_obj _ _)).2 (exactAt_succ X F q)

end WeilConjectures.CurveTrace.Godement.Normalized


