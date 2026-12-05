-- Prove2me | Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu
-- name    : WeilConjectures_TraceFormula_ProjMu
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:15:51.992011+00:00
-- url     : https://prove2.me/theorems/5c706678-c1a1-5911-8a64-4943a07d60bb
-- title:
--   Multiplication of forms $\mathbb P^N_R\times_R\mathbb P^1_R\to\mathbb P^{N+1}_R$
-- statement:
--   Let $R$ be a commutative ring and $N\in\mathbb N$.
--   - `vecPoly v` is the polynomial $\sum_a v_aT^a$ with coefficient vector $v\in A^n$: its coefficients (`coeff_vecPoly`, `coeff_vecPoly_fin`), its image under a ring map (`map_vecPoly`), scaling by a constant (`vecPoly_mul_left`), $\deg\le n$ for $v\in A^{n+1}$ (`natDegree_vecPoly_le`), and $\ne0$ as soon as some $v_j\ne0$ (`vecPoly_ne_zero`).
--   - `SP R N` is $\mathbb P^N_R\times_R\mathbb P^1_R$, with projections `p₁`, `p₂` and structure map `πS` to $\operatorname{Spec}R$. The opens $D_+(X_i)$ cover $\mathbb P^M_R$ (`iSup_DX`), so the opens `VS (i,e)` $=p_1^{-1}D_+(X_i)\cap p_2^{-1}D_+(Y_e)$ cover `SP R N` (`iSup_VS`).
--   - `xS`, `yS` are the pulled-back ratios $X_a/X_i$ and $Y_b/Y_e$ on an open inside $p_1^{-1}D_+(X_i)$, resp. $p_2^{-1}D_+(Y_e)$; $X_i/X_i=Y_e/Y_e=1$ (`xS_self`, `yS_self`). `cS (i,e)` is the coefficient vector, of length $N+2$, of $fg$ with $f=\sum_a(X_a/X_i)T^a$ and $g=\sum_b(Y_b/Y_e)T^b$.
--   - The coefficients `cS (i,e)` have no common zero on `VS (i,e)` (`iSup_cS`): at each point, $f$ and $g$ stay nonzero in the residue field, hence so does $fg$. For a morphism $a:T\to\mathbb P^M_R$, the pulled-back ratios satisfy $X_j/X_i=(X_k/X_i)(X_j/X_k)$ and $X_k/X_i$ is a unit where both charts meet (`appLE_rX_mul`, `isUnit_appLE_rX`). Hence on overlaps `cS (i,e)` $=u\cdot$`cS (i',e')` for the unit $u=(X_{i'}/X_i)(Y_{e'}/Y_e)$ (`cS_compat`).
--   - `μ R N : SP R N ⟶ PS R (N+1)` is the morphism glued from these local coordinates, $([f],[g])\mapsto[fg]$. It is described on each `VS (i,e)` by `cS (i,e)` (`describes_μ`) and lies over $\operatorname{Spec}R$ (`μ_π`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.10 (tag 0A4F), proof: the finite surjective morphism $\mathbf P^1_S\times_S\dots\times_S\mathbf P^1_S\to\mathbf P^n_S$ given by multiplying the linear forms $x_it+y_i$, p. 186; here built one factor at a time, $\mathbb P^N\times\mathbb P^1\to\mathbb P^{N+1}$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_aa.Def_WeilConjectures_TraceFormula_ProjGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Multiplication of forms $\mathbb P^N_R\times_R\mathbb P^1_R\to\mathbb P^{N+1}_R$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization Opposite

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

section VecPoly

open Polynomial

variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}

/-- The polynomial with the given coefficient vector, sum of v a times T to the power a. -/
def vecPoly (v : Fin n → A) : A[X] := ∑ a : Fin n, monomial (a : ℕ) (v a)

lemma coeff_vecPoly (v : Fin n → A) (m : ℕ) :
    (vecPoly v).coeff m = if h : m < n then v ⟨m, h⟩ else 0 := by
  rw [vecPoly, finsetSum_coeff]
  simp_rw [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      exact fun e ↦ hb (Fin.ext e)
    · simp
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [if_neg]
    exact fun e ↦ h (e ▸ b.2)

lemma coeff_vecPoly_fin (v : Fin n → A) (j : Fin n) : (vecPoly v).coeff j = v j := by
  rw [coeff_vecPoly, dif_pos j.2]

lemma map_vecPoly (φ : A →+* B) (v : Fin n → A) : (vecPoly v).map φ = vecPoly (φ ∘ v) := by
  ext m
  rw [coeff_map, coeff_vecPoly, coeff_vecPoly]
  split_ifs <;> simp

lemma vecPoly_mul_left (u : A) (v : Fin n → A) :
    vecPoly (fun a ↦ u * v a) = C u * vecPoly v := by
  ext m
  rw [coeff_C_mul, coeff_vecPoly, coeff_vecPoly]
  split_ifs <;> simp

lemma natDegree_vecPoly_le (v : Fin (n + 1) → A) : (vecPoly v).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_vecPoly, dif_neg (by omega)]

lemma vecPoly_ne_zero {v : Fin n → A} {j : Fin n} (hj : v j ≠ 0) : vecPoly v ≠ 0 := by
  intro h
  apply hj
  have := coeff_vecPoly_fin v j
  rw [h, coeff_zero] at this
  exact this.symm

end VecPoly

variable (R : Type) [CommRing R] (N : ℕ)

/-- The product of projective N-space and the projective line over R. -/
abbrev SP : Scheme.{0} := pullback (ProjSpace.π R N) (ProjSpace.π R 1)

/-- The first projection from the product to projective N-space. -/
abbrev p₁ : SP R N ⟶ PS R N := pullback.fst _ _

/-- The second projection from the product to the projective line. -/
abbrev p₂ : SP R N ⟶ PS R 1 := pullback.snd _ _

/-- The structure morphism of the product to Spec R. -/
abbrev πS : SP R N ⟶ Spec (.of R) := p₁ R N ≫ ProjSpace.π R N

variable {R N}

/-- The chart of the product where the coordinates X_i and Y_e do not vanish. -/
abbrev VS (ie : Fin (N + 1) × Fin 2) : (SP R N).Opens :=
  p₁ R N ⁻¹ᵁ DX R N ie.1 ⊓ p₂ R N ⁻¹ᵁ DX R 1 ie.2

lemma iSup_DX (M : ℕ) : ⨆ i, DX R M i = ⊤ :=
  Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
    (fun j : Fin (M + 1) ↦ (MvPolynomial.X j : MvPolynomial (Fin (M + 1)) R))
    (ProjSpace.irrelevant_le_span_X R M)

lemma iSup_VS : ⨆ ie, VS (R := R) (N := N) ie = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h1 : p₁ R N x ∈ ⨆ i, DX R N i := by rw [iSup_DX]; trivial
  have h2 : p₂ R N x ∈ ⨆ e, DX R 1 e := by rw [iSup_DX]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 h1
  obtain ⟨e, he⟩ := TopologicalSpace.Opens.mem_iSup.1 h2
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨(i, e), ⟨hi, he⟩⟩

/-- The ratio X_a / X_i, pulled back along the first projection to an open where X_i does not vanish. -/
abbrev xS {V : (SP R N).Opens} (i : Fin (N + 1)) (hV : V ≤ p₁ R N ⁻¹ᵁ DX R N i) (a : Fin (N + 1)) :
    Γ(SP R N, V) := (p₁ R N).appLE (DX R N i) V hV (rX R N i a)

/-- The ratio Y_b / Y_e, pulled back along the second projection to an open where Y_e does not vanish. -/
abbrev yS {V : (SP R N).Opens} (e : Fin 2) (hV : V ≤ p₂ R N ⁻¹ᵁ DX R 1 e) (b : Fin 2) :
    Γ(SP R N, V) := (p₂ R N).appLE (DX R 1 e) V hV (rX R 1 e b)

/-- The coefficients of the product of the two polynomials built from the ratios X_a / X_i and Y_b / Y_e on a chart. -/
def cS (ie : Fin (N + 1) × Fin 2) (k : Fin (N + 1 + 1)) : Γ(SP R N, VS ie) :=
  (vecPoly (xS (V := VS ie) ie.1 inf_le_left) * vecPoly (yS (V := VS ie) ie.2 inf_le_right)).coeff k

lemma xS_self {V : (SP R N).Opens} (i : Fin (N + 1)) (hV : V ≤ p₁ R N ⁻¹ᵁ DX R N i) :
    xS i hV i = 1 := by
  rw [xS, rX_self, map_one]

lemma yS_self {V : (SP R N).Opens} (e : Fin 2) (hV : V ≤ p₂ R N ⁻¹ᵁ DX R 1 e) :
    yS e hV e = 1 := by
  rw [yS, rX_self, map_one]

lemma iSup_cS (ie : Fin (N + 1) × Fin 2) :
    ⨆ k, (SP R N).basicOpen (cS ie k) = VS ie := by
  refine le_antisymm (iSup_le fun k ↦ (SP R N).basicOpen_le _) ?_
  intro x hx
  let φ : Γ(SP R N, VS ie) →+* IsLocalRing.ResidueField ((SP R N).presheaf.stalk x) :=
    (IsLocalRing.residue _).comp ((SP R N).presheaf.germ (VS ie) x hx).hom
  have hmem : ∀ s : Γ(SP R N, VS ie), φ s ≠ 0 → x ∈ (SP R N).basicOpen s := by
    intro s hs
    rw [Scheme.mem_basicOpen _ _ x hx]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hs
  have hF : (vecPoly (xS (V := VS ie) ie.1 inf_le_left)).map φ ≠ 0 := by
    rw [map_vecPoly]
    refine vecPoly_ne_zero (j := ie.1) ?_
    simp [xS_self]
  have hG : (vecPoly (yS (V := VS ie) ie.2 inf_le_right)).map φ ≠ 0 := by
    rw [map_vecPoly]
    refine vecPoly_ne_zero (j := ie.2) ?_
    simp [yS_self]
  have hP := mul_ne_zero hF hG
  rw [← Polynomial.map_mul] at hP
  obtain ⟨m, hm⟩ : ∃ m, ((vecPoly (xS (V := VS ie) ie.1 inf_le_left) *
      vecPoly (yS (V := VS ie) ie.2 inf_le_right)).map φ).coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP (Polynomial.ext fun m ↦ by rw [hall m, Polynomial.coeff_zero])
  have hdeg : m ≤ N + 1 := by
    by_contra hlt
    apply hm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (by omega : N + 1 < m))
    refine (Polynomial.natDegree_map_le).trans ((Polynomial.natDegree_mul_le).trans ?_)
    have h1 := natDegree_vecPoly_le (xS (R := R) (N := N) (V := VS ie) ie.1 inf_le_left)
    have h2 := natDegree_vecPoly_le (yS (R := R) (N := N) (V := VS ie) ie.2 inf_le_right)
    omega
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨m, by omega⟩, hmem _ ?_⟩
  rw [cS, ← Polynomial.coeff_map]
  exact hm

lemma appLE_rX_mul {M : ℕ} {T : Scheme.{0}} (a : T ⟶ PS R M) {W : T.Opens} (i k j : Fin (M + 1))
    (h₁ : W ≤ a ⁻¹ᵁ DX R M i) (h₂ : W ≤ a ⁻¹ᵁ DX R M k) :
    a.appLE (DX R M i) W h₁ (rX R M i j) =
      a.appLE (DX R M i) W h₁ (rX R M i k) * a.appLE (DX R M k) W h₂ (rX R M k j) := by
  have hW : W ≤ a ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
      (MvPolynomial.X i * MvPolynomial.X k) := by
    rw [Proj.basicOpen_mul, Scheme.Hom.preimage_inf]
    exact le_inf h₁ h₂
  have e := congrArg (a.appLE _ W hW) (rX_mul i k j)
  rw [map_mul, resX, appLE_resT', appLE_resT', appLE_resT'] at e
  exact e

lemma isUnit_appLE_rX {M : ℕ} {T : Scheme.{0}} (a : T ⟶ PS R M) {W : T.Opens} (i k : Fin (M + 1))
    (h₁ : W ≤ a ⁻¹ᵁ DX R M i) (h₂ : W ≤ a ⁻¹ᵁ DX R M k) :
    IsUnit (a.appLE (DX R M i) W h₁ (rX R M i k)) := by
  refine IsUnit.of_mul_eq_one (a.appLE (DX R M k) W h₂ (rX R M k i)) ?_
  rw [← appLE_rX_mul a i k i h₁ h₂, rX_self, map_one]

lemma cS_compat (ie ie' : Fin (N + 1) × Fin 2) :
    ∃ u : Γ(SP R N, VS ie ⊓ VS ie'), IsUnit u ∧ ∀ k,
      resT inf_le_left (cS ie k) = u * resT inf_le_right (cS ie' k) := by
  let W := VS (R := R) (N := N) ie ⊓ VS ie'
  have h1 : W ≤ p₁ R N ⁻¹ᵁ DX R N ie.1 := inf_le_left.trans inf_le_left
  have h1' : W ≤ p₁ R N ⁻¹ᵁ DX R N ie'.1 := inf_le_right.trans inf_le_left
  have h2 : W ≤ p₂ R N ⁻¹ᵁ DX R 1 ie.2 := inf_le_left.trans inf_le_right
  have h2' : W ≤ p₂ R N ⁻¹ᵁ DX R 1 ie'.2 := inf_le_right.trans inf_le_right
  let u₁ := xS ie.1 h1 ie'.1
  let u₂ := yS ie.2 h2 ie'.2
  refine ⟨u₁ * u₂, (isUnit_appLE_rX _ _ _ h1 h1').mul (isUnit_appLE_rX _ _ _ h2 h2'), fun k ↦ ?_⟩
  have hF : (vecPoly (xS (V := VS ie) ie.1 inf_le_left)).map (resT (inf_le_left : W ≤ VS ie)).hom =
      Polynomial.C u₁ * (vecPoly (xS (V := VS ie') ie'.1 inf_le_left)).map
        (resT (inf_le_right : W ≤ VS ie')).hom := by
    rw [map_vecPoly, map_vecPoly, ← vecPoly_mul_left]
    congr 1
    funext a
    simp only [Function.comp_apply, xS, appLE_resT]
    exact appLE_rX_mul _ _ _ _ h1 h1'
  have hG : (vecPoly (yS (V := VS ie) ie.2 inf_le_right)).map (resT (inf_le_left : W ≤ VS ie)).hom =
      Polynomial.C u₂ * (vecPoly (yS (V := VS ie') ie'.2 inf_le_right)).map
        (resT (inf_le_right : W ≤ VS ie')).hom := by
    rw [map_vecPoly, map_vecPoly, ← vecPoly_mul_left]
    congr 1
    funext b
    simp only [Function.comp_apply, yS, appLE_resT]
    exact appLE_rX_mul _ _ _ _ h2 h2'
  change (resT (inf_le_left : W ≤ VS ie)).hom (cS ie k) =
    u₁ * u₂ * (resT (inf_le_right : W ≤ VS ie')).hom (cS ie' k)
  rw [cS, cS, ← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul,
    Polynomial.map_mul, hF, hG, mul_mul_mul_comm, ← Polynomial.C_mul, Polynomial.coeff_C_mul]

variable (R N)

/-- The multiplication of forms from the product of projective N-space and the projective line to projective (N+1)-space. -/
def μ : SP R N ⟶ PS R (N + 1) :=
  gluePN (πS R N) VS iSup_VS cS iSup_cS cS_compat

lemma μ_π : μ R N ≫ ProjSpace.π R (N + 1) = πS R N := gluePN_π _ _ _ _ _ _

variable {R N}

theorem describes_μ (ie : Fin (N + 1) × Fin 2) : Describes (μ R N) (VS ie) (cS ie) :=
  describes_gluePN _ _ _ _ _ _ ie

end WeilConjectures.TraceFormula.Proj


