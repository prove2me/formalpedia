-- Prove2me | Definitions.hex_13.hex_7b.Def_WeilConjectures_TraceFormula_FinitenessCoverAffine
-- name    : WeilConjectures_TraceFormula_FinitenessCoverAffine
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:18.771753+00:00
-- url     : https://prove2.me/theorems/137b99c6-441f-5fd7-a860-796422824aa4
-- title:
--   Descent of a frame along a faithfully flat étale algebra
-- statement:
--   A *frame* of an abelian étale sheaf $L$ over an étale $W\to X$ is a group map $f:M_0\to L(W)$ from a finite abelian group such that, for every étale $V\to W$, the induced map from locally constant functions $V\to M_0$ to $L(V)$ is bijective (`IsFrame`): a trivialization $L|_W\cong\underline{M_0}$. Over an affine $Z\cong\operatorname{Spec}R$, given a frame $x$ over $\operatorname{Spec}S$ with $S$ étale over $R$:
--   - `gFunF φ₁ φ₂`: the locally constant function with values in $\mathrm{Aut}(M_0)$ comparing the two pulled-back frames along $\varphi_1,\varphi_2:S\to T$ (additive, trivial on the diagonal, compatible with base change);
--   - `cocycleF`: the resulting descent cocycle on $S\otimes_RS$; `Cf` the étale $R$-algebra it descends to, with its structure maps `incRf`, `incLf`, `pf`, `qf`, the family of idempotents `famf`, the function `hf`, and the frame `zS` over $S\otimes_R$ `Cf`.
--   - `lcOf_apply_eq_idx'`, `idemOf_apply_eq_idx'`: values of locally constant functions defined by idempotents.
--
--   **Formalization Note.** `Cf` is registered as étale over $R$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_11.hex_4d.Def_WeilConjectures_Etale_TorsorSection
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
import Definitions.hex_55.hex_99.Def_WeilConjectures_TraceFormula_GroupTorsorDescentAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent of a frame along a faithfully flat étale algebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

lemma lcOf_apply_eq_idx' {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Type u} [CommRing T]
    {f : ι → T} (hf : IsOrthFamily f) {Y : Scheme.{u}} (m : Y ⟶ Spec (CommRingCat.of T)) (y : Y) :
    lcOf hf (m y) = (hf.map (ptMap m y)).idx :=
  lcOf_eq_idx hf (ptMap m y) (m y) (mem_asIdeal_iff m y)

lemma idemOf_apply_eq_idx' {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Type u} [CommRing T]
    (g : LocallyConstant (PrimeSpectrum T) ι) {Y : Scheme.{u}} (m : Y ⟶ Spec (CommRingCat.of T))
    (y : Y) : g (m y) = ((isOrthFamily_idemOf g).map (ptMap m y)).idx :=
  idemOf_eq_idx g (ptMap m y) (m y) (mem_asIdeal_iff m y)

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S]
  {x : M₀ →+ Γs L (obj θ S)}

/-- The `Aut(M₀)`-valued locally constant function comparing the frames pulled back along `φ₁` and `φ₂`. -/
def gFunF (hx : IsFrame x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ₁ φ₂ : S →ₐ[R] T) : LocallyConstant (PrimeSpectrum T) (AddAut M₀) :=
  dlt (hx.restrict (homOf θ φ₁)) (hx.restrict (homOf θ φ₂))

lemma frSmul_gFunF (hx : IsFrame x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ₁ φ₂ : S →ₐ[R] T) :
    frSmul (frRes x (homOf θ φ₁)) (gFunF hx φ₁ φ₂) = frRes x (homOf θ φ₂) :=
  frSmul_dlt _ _

lemma gFunF_eq (hx : IsFrame x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ₁ φ₂ : S →ₐ[R] T) (g : LocallyConstant (PrimeSpectrum T) (AddAut M₀))
    (hg : frSmul (frRes x (homOf θ φ₁)) g = frRes x (homOf θ φ₂)) : gFunF hx φ₁ φ₂ = g :=
  dlt_eq _ _ hg

lemma gFunF_comap (hx : IsFrame x) {T T' : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    [CommRing T'] [Algebra R T'] [Algebra.Etale R T'] (φ₁ φ₂ : S →ₐ[R] T) (ψ : T →ₐ[R] T') :
    (gFunF hx φ₁ φ₂).comap ⟨PrimeSpectrum.comap ψ.toRingHom, PrimeSpectrum.continuous_comap _⟩ =
      gFunF hx (ψ.comp φ₁) (ψ.comp φ₂) := by
  symm
  apply gFunF_eq
  have e : (gFunF hx φ₁ φ₂).comap ⟨PrimeSpectrum.comap ψ.toRingHom,
      PrimeSpectrum.continuous_comap _⟩ = lcComap (homOf θ ψ) (gFunF hx φ₁ φ₂) := by
    refine LocallyConstant.ext fun p ↦ ?_
    change gFunF hx φ₁ φ₂ (PrimeSpectrum.comap ψ.toRingHom p) =
      gFunF hx φ₁ φ₂ ((homOf θ ψ).left p)
    rw [homOf_left_apply]
  rw [e, ← homOf_comp, ← homOf_comp, ← frRes_frRes, ← frRes_frRes, ← frRes_frSmul,
    frSmul_gFunF]

lemma gFunF_add (hx : IsFrame x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ₁ φ₂ φ₃ : S →ₐ[R] T) : gFunF hx φ₁ φ₃ = gFunF hx φ₁ φ₂ + gFunF hx φ₂ φ₃ :=
  dlt_add _ _ _

lemma gFunF_self (hx : IsFrame x) {T : Type u} [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (φ : S →ₐ[R] T) : gFunF hx φ φ = 0 :=
  dlt_self _

/-- The descent cocycle on `S ⊗[R] S` attached to a frame over `Spec S`. -/
def cocycleF (hx : IsFrame x) : GCocycle R S (AddAut M₀) where
  e := idemOf (gFunF hx (inl R S) (inr R S))
  isOrth := isOrthFamily_idemOf _
  diag a := by
    have h := idemOf_comap (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
      (gFunF hx (inl R S) (inr R S)) a
    rw [gFunF_comap] at h
    have h1 : (Algebra.TensorProduct.lmul' R (S := S)).comp (inl R S) = AlgHom.id R S := by
      ext; simp
    have h2 : (Algebra.TensorProduct.lmul' R (S := S)).comp (inr R S) = AlgHom.id R S := by
      ext; simp
    rw [h1, h2, gFunF_self, idemOf_zero'] at h
    exact h.symm
  cocycle y := by
    have hc : ∀ (ψ : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)) (a : AddAut M₀),
        ψ (idemOf (gFunF hx (inl R S) (inr R S)) a) =
          idemOf (gFunF hx (ψ.comp (inl R S)) (ψ.comp (inr R S))) a := fun ψ a ↦ by
      have h := idemOf_comap ψ.toRingHom (gFunF hx (inl R S) (inr R S)) a
      rw [gFunF_comap] at h
      exact h.symm
    rw [hc, p13_inl', p13_inr]
    simp_rw [hc, p12_inl, p12_inr]
    have h23 : (p23 R S).comp (inl R S) = q2 := rfl
    have h33 : (p23 R S).comp (inr R S) = q3 := rfl
    rw [h23, h33, gFunF_add hx q1 q2 q3, idemOf_add']

variable [Module.FaithfullyFlat R S]

/-- The étale `R`-algebra descended from the cocycle `cocycleF`. -/
abbrev Cf (hx : IsFrame x) : Type u := descG (cocycleF hx)

/-- `Cf` is étale over `R`. Registered as an instance. -/
instance etale_Cf (hx : IsFrame x) : Algebra.Etale R (Cf hx) := etale_descG _

/-- The inclusion `Cf → S ⊗[R] Cf`. -/
abbrev incRf (hx : IsFrame x) : Cf hx →ₐ[R] S ⊗[R] Cf hx := Algebra.TensorProduct.includeRight

/-- The inclusion `S → S ⊗[R] Cf`. -/
abbrev incLf (hx : IsFrame x) : S →ₐ[R] S ⊗[R] Cf hx := Algebra.TensorProduct.includeLeft (S := R)

/-- The étale map `Spec (S ⊗[R] Cf) ⟶ Spec Cf` over `Z`. -/
abbrev pf (hx : IsFrame x) : obj θ (S ⊗[R] Cf hx) ⟶ obj θ (Cf hx) := homOf θ (incRf hx)

/-- The étale map `Spec (S ⊗[R] Cf) ⟶ Spec S` over `Z`. -/
abbrev qf (hx : IsFrame x) : obj θ (S ⊗[R] Cf hx) ⟶ obj θ S := homOf θ (incLf hx)

/-- The orthogonal idempotents of `S ⊗[R] Cf` indexed by `Aut(M₀)`. -/
abbrev famf (hx : IsFrame x) : AddAut M₀ → S ⊗[R] Cf hx :=
  fun a ↦ (descEquivG (cocycleF hx)).symm (Pi.single a 1)

lemma isOrth_famf (hx : IsFrame x) : IsOrthFamily (famf hx) :=
  (isOrthFamily_single (S := S)).map (descEquivG (cocycleF hx)).symm.toAlgHom.toRingHom

/-- The `Aut(M₀)`-valued locally constant function defined by the idempotents `famf`. -/
abbrev hf (hx : IsFrame x) : LocallyConstant (obj θ (S ⊗[R] Cf hx)).left (AddAut M₀) :=
  lcOf (isOrth_famf hx)

/-- The frame over `Spec (S ⊗[R] Cf)`: the pulled-back frame twisted by `hf`. -/
def zS (hx : IsFrame x) : M₀ →+ Γs L (obj θ (S ⊗[R] Cf hx)) :=
  frSmul (frRes x (qf hx)) (hf hx)

lemma isFrame_zS (hx : IsFrame x) : IsFrame (zS hx) := (hx.restrict _).smul _

lemma hf_apply (hx : IsFrame x) {Y : Z.Etale} (k : Y ⟶ obj θ (S ⊗[R] Cf hx)) (y₀ : Y.left) :
    hf hx (k.left y₀) = hindG (cocycleF hx) (ptMap k.left y₀) :=
  (lcOf_apply_eq_idx' (isOrth_famf hx) k.left y₀).trans
    ((isOrth_famf hx |>.map (ptMap k.left y₀)).eq_idx
      (ind_spec ((ptMap k.left y₀).comp
        (descEquivG (cocycleF hx)).symm.toAlgHom.toRingHom))).symm

lemma frRes_zS (hx : IsFrame x) {Y : Z.Etale} (a : Y ⟶ obj θ (S ⊗[R] Cf hx)) :
    frRes (zS hx) a = frSmul (frRes x (a ≫ qf hx)) (lcComap a (hf hx)) := by
  rw [zS, frRes_frSmul, frRes_frRes]

lemma frSmul_pair (hx : IsFrame x) {Y : Z.Etale} (a b : Y ⟶ obj θ (S ⊗[R] Cf hx)) :
    frSmul (frRes x (b ≫ qf hx)) (lcComap (pairHom (b ≫ qf hx) (a ≫ qf hx))
      (gFunF hx (inl R S) (inr R S))) = frRes x (a ≫ qf hx) := by
  have h := congrArg (fun f ↦ frRes f (pairHom (b ≫ qf hx) (a ≫ qf hx)))
    (frSmul_gFunF hx (inl R S) (inr R S))
  dsimp only at h
  rw [frRes_frSmul, frRes_frRes, frRes_frRes, pairHom_inl, pairHom_inr] at h
  exact h

lemma range_pf (hx : IsFrame x) : Set.range (pf hx).left = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro P
  obtain ⟨Q, hQ⟩ := surjective_comap_includeRight (R := R) (S := S) (C := Cf hx) P
  exact ⟨Q, (homOf_left_apply (incRf hx) Q).trans hQ⟩

end WeilConjectures.TraceFormula.Finiteness


