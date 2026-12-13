-- Prove2me | Definitions.hex_5b.hex_33.Def_LPCA_CoordinatePrimeStructure_Target_Defs
-- name    : LPCA_CoordinatePrimeStructure_Target_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-13T15:54:01.226919+00:00
-- url     : https://prove2.me/theorems/5b332617-a9a5-577d-86ba-774e3934b63a
-- title:
--   Theorem 6.2 — graded pieces of the Boolean tensor target
-- statement:
--   # Coordinate-prime structure theorem: the graded pieces of the tensor target
--
--   Fix a finite vertex set $V$, a simplicial complex $\Delta$ on $V$, a field $\Bbbk$, and a coordinate set $U\subseteq V$ with complement $T=V\setminus U$. For $A\subseteq U$ let
--   $$\Gamma_A(\Delta)=\{\tau\subseteq T : A\cup\tau\in\Delta\},$$
--   and let $M_A\subseteq \Bbbk[x_u : u\in U]$ be the $\Bbbk$-span of the monomials $x^c$, $c\in\mathbb N^U$, whose positive support $\operatorname{supp}_+(c)=\{u : c_u>0\}$ is exactly $A$. The tensor target of Theorem 6.2 is
--   $$\mathcal T^q=\bigoplus_{A\subseteq U} H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_A(\Delta)]\bigr)\otimes_\Bbbk M_A .$$
--
--   This file adds the bookkeeping needed to state the multidegree and $x_u$-action parts of the theorem.
--
--   * **Support under an increment.** If $c'=c+e_u$ for some $u\in U$, then $\operatorname{supp}_+(c')=\operatorname{supp}_+(c)\cup\{u\}$; in particular $\operatorname{supp}_+(c)\subseteq\operatorname{supp}_+(c')$.
--   * **Summands.** The summand of $\mathcal T^q$ indexed by $A$ is $H^q_{\mathfrak m_T}(\Bbbk[\Gamma_A(\Delta)])\otimes_\Bbbk M_A$.
--   * **The leg of an exponent.** For $c\in\mathbb N^U$ with $A=\operatorname{supp}_+(c)$, the $\Bbbk$-linear map $h\mapsto h\otimes x^c$ embeds $H^q_{\mathfrak m_T}(\Bbbk[\Gamma_A(\Delta)])$ into the $A$-summand of $\mathcal T^q$.
--   * **Graded pieces of the target.** For $c\in\mathbb N^U$ and $b\in\mathbb Z^T$, the $(c;b)$-piece of $\mathcal T^q$ is the image under this leg of the degree-$b$ part of $H^q_{\mathfrak m_T}(\Bbbk[\Gamma_{\operatorname{supp}_+(c)}(\Delta)])$:
--   $$\mathcal T^q_{(c;b)} = H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_{\operatorname{supp}_+(c)}(\Delta)]\bigr)_b\otimes x^c .$$
--   The $\mathbb Z^T$-grading of the local cohomology is the one realised by the homogeneous Čech inclusions of the published support-cohomology pieces, with $T$ ordered by the restriction of the fixed rank embedding $V\hookrightarrow\mathbb N$.
--   * **Multiplication by an uninverted variable.** For $u\in U$ and $B=A\cup\{u\}$, multiplication by $x_u$ maps $M_A$ into $M_B$; this is recorded as a $\Bbbk$-linear map $M_A\to M_B$ whose value on $m$ is the polynomial $x_u\,m$. When $u\in A$ this is the exponent shift inside $M_A$.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Section 6 "Coordinate primes and Boolean multiplication diagrams" (setup before §6.1: T = [n] \ U, Γ_A(Δ) = {τ ⊆ T : A ∪ τ ∈ Δ}, M_A = ⊗_{u∈A} x_u k[x_u]) and §6.1, Theorem 6.2 (the direct-sum isomorphism, the multidegree formula, and items (i)–(ii)). Statement-level objects for the formal statement LPCA.coordinatePrimeStructureTheorem: the summands, the (c;b) graded pieces of the target ⊕_{A⊆U} H^q_{m_T}(k[Γ_A(Δ)]) ⊗_k M_A, and multiplication by x_u from M_A to M_{A∪{u}}. Builds on the published LPCA Theorem 6.1 bundles (CoordinateTensorTarget_SixOne, CoordinateMonomialSpace_SixOne, CoordinateDegreeIndices_SixOne, SupportCohomologyPieces).

import Definitions.hex_0a.hex_9c.Def_LPCA_Solutions_LPCA_CoordinateTensorTarget_SixOne20261024_Defs
import Definitions.hex_df.hex_53.Def_LPCA_Solutions_LPCA_CoordinateMonomialSpace_SixOne20261024_Defs
import Definitions.hex_b2.hex_66.Def_LPCA_Solutions_LPCA_CoordinateDegreeIndices_SixOne20261024_Defs
import Definitions.hex_8a.hex_47.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_Defs
import Definitions.hex_a9.hex_e1.Def_LPCA_Solutions_LPCA_CoordinateBooleanDiagram_SixOne20261024_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

universe u

section

open CategoryTheory TensorProduct

variable {V : Type u} [DecidableEq V] [Fintype V]

theorem coordinateExponentSupport_increment (U : Finset V)
    (c c' : {v : V // v ∈ U} → ℕ) (j : {v : V // v ∈ U})
    (hcc : ∀ v, c' v = c v + if v = j then 1 else 0) :
    coordinateExponentSupport U c' = insert j.1 (coordinateExponentSupport U c) := by
  ext v
  simp only [coordinateExponentSupport, coordinateVertexEmbedding, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_cases hwj : w = j
    · left; rw [hwj]
    · right
      refine ⟨w, ?_, rfl⟩
      rw [hcc w, if_neg hwj] at hw
      simpa using hw
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨j, by rw [hcc j, if_pos rfl]; omega, rfl⟩
    · refine ⟨w, ?_, rfl⟩
      rw [hcc w]
      split_ifs <;> omega

theorem coordinateExponentSupport_increment_subset (U : Finset V)
    (c c' : {v : V // v ∈ U} → ℕ) (j : {v : V // v ∈ U})
    (hcc : ∀ v, c' v = c v + if v = j then 1 else 0) :
    coordinateExponentSupport U c ⊆ coordinateExponentSupport U c' := by
  rw [coordinateExponentSupport_increment U c c' j hcc]
  exact Finset.subset_insert _ _


variable (k : Type u) [Field k]

/-- The summand family of the tensor target. -/
noncomputable abbrev coordinateTensorSummand (K : Complex V) (U : Finset V) (q : ℕ) :
    Set.Iic U → Type u :=
  fun A => coordinateGammaSupportField k K U A.1 q ⊗[k] coordinateMonomialSpace k U A.1

/-- The `k`-linear embedding `h ↦ h ⊗ x^c` of the `Γ_{supp c}` cohomology into the
`supp c` summand of the tensor target. -/
noncomputable def coordinateTensorLeg (K : Complex V) (U : Finset V) (q : ℕ)
    (c : {v : V // v ∈ U} → ℕ) :
    coordinateGammaSupportField k K U (coordinateExponentSupport U c) q →ₗ[k]
      coordinateTensorTargetModule k K U q :=
  (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
      ⟨coordinateExponentSupport U c, coordinateExponentSupport_subset U c⟩) ∘ₗ
    (TensorProduct.mk k _ _).flip (coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩)

theorem coordinateTensorLeg_apply (K : Complex V) (U : Finset V) (q : ℕ)
    (c : {v : V // v ∈ U} → ℕ) (h : coordinateGammaSupportField k K U (coordinateExponentSupport U c) q) :
    coordinateTensorLeg k K U q c h =
      DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
        ⟨coordinateExponentSupport U c, coordinateExponentSupport_subset U c⟩
        (h ⊗ₜ[k] coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩) := rfl

/-- The `(c;b)` multidegree piece of the tensor target: `H^q_{m_T}(k[Γ_A])_b ⊗ x^c`,
`A = supp c`, placed in the summand `A`. -/
noncomputable def coordinateTensorTargetPiece (rank : V ↪ ℕ) (K : Complex V) (U : Finset V)
    (q : ℕ) (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ) :
    Submodule k (coordinateTensorTargetModule k K U q) :=
  Submodule.map (coordinateTensorLeg k K U q c)
    (supportCohomologyPiece k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q)

/-- Multiplication by the uninverted variable `x_u`, `u ∈ U`, from `M_A` to `M_B`,
`B = A ∪ {u}`. -/
noncomputable def coordinateMonomialMul (U A B : Finset V) (u : {v : V // v ∈ U})
    (hB : insert u.1 A = B) :
    coordinateMonomialSpace k U A →ₗ[k] coordinateMonomialSpace k U B :=
  LinearMap.codRestrict (coordinateMonomialSpace k U B)
    ((LinearMap.mulLeft k (MvPolynomial.X u : MvPolynomial {v : V // v ∈ U} k)) ∘ₗ
      (coordinateMonomialSpace k U A).subtype) (by
    intro m
    rw [coordinateMonomialSpace, MvPolynomial.mem_restrictSupport_iff]
    intro d hd
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.mulLeft_apply] at hd
    rw [MvPolynomial.support_X_mul, Finset.coe_map, Set.mem_image] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    have hm : d' ∈ {d : {v : V // v ∈ U} →₀ ℕ | coordinateExponentSupport U (fun v => d v) = A} :=
      Iff.mp (MvPolynomial.mem_restrictSupport_iff k) m.2 hd'
    simp only [Set.mem_setOf_eq] at hm ⊢
    rw [← hB, ← hm]
    refine coordinateExponentSupport_increment U (fun v => d' v) _ u ?_
    intro v
    simp only [addLeftEmbedding_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hv : v = u
    · subst hv; simp [add_comm]
    · rw [if_neg (Ne.symm hv), if_neg hv]; simp)

theorem coordinateMonomialMul_apply (U A B : Finset V) (u : {v : V // v ∈ U})
    (hB : insert u.1 A = B) (m : coordinateMonomialSpace k U A) :
    ((coordinateMonomialMul k U A B u hB m : coordinateMonomialSpace k U B) :
        MvPolynomial {v : V // v ∈ U} k) = MvPolynomial.X u * (m : MvPolynomial {v : V // v ∈ U} k) :=
  rfl


end

end LPCA


