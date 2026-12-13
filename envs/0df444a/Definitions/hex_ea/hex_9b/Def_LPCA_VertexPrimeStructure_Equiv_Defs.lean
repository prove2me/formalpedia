-- Prove2me | Definitions.hex_ea.hex_9b.Def_LPCA_VertexPrimeStructure_Equiv_Defs
-- name    : LPCA_VertexPrimeStructure_Equiv_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-13T20:05:34.464942+00:00
-- url     : https://prove2.me/theorems/ea9b07bb-dff2-538c-acec-d05602fa880f
-- title:
--   Theorem 2.5 — vertex structure isomorphism, $S'$-linearity and graded pieces
-- statement:
--   Fix a simplicial complex $\Delta$ on a finite vertex set $V$, a field $\Bbbk$, a vertex $i$, and $q\ge 0$. Put $S'=\Bbbk[x_j:j\neq i]$ and $\mathfrak m'=(x_j:j\ne i)$, and write $\mathfrak p_i=(x_j:j\neq i)S$.
--
--   This bundle builds the isomorphism of Theorem 2.5,
--   $$\Phi:\ H^q_{\mathfrak p_i}(\Bbbk[\Delta])\ \xrightarrow{\ \cong\ }\ H^q_{\mathfrak m'}(\Bbbk[\operatorname{del}_\Delta(i)])\ \oplus\ \bigl(H^q_{\mathfrak m'}(\Bbbk[\operatorname{link}_\Delta(i)])\otimes_\Bbbk x_i\Bbbk[x_i]\bigr),$$
--   and proves its properties.
--
--   * `vertexTensorTargetFieldModule`: the $\Bbbk$-vector space structure on the target `vertexTensorTargetModule` (the product of the deletion summand with the tensor product of the link summand and the ideal $x_i\Bbbk[x_i]$).
--   * `vertexStructureEquiv`: the $\Bbbk$-linear isomorphism $\Phi$. It composes the vertex decomposition `vertexSupportFieldEquiv` (deletion summand in $x_i$-degree $0$, one copy of the link summand for each $x_i$-degree $c\ge 1$) with the identification $\bigoplus_{n\ge 0}L\cong L\otimes_\Bbbk x_i\Bbbk[x_i]$, $e_n\otimes l\mapsto l\otimes x_i^{n+1}$.
--   * `vertexStructureEquiv_zero_inclusion`, `vertexStructureEquiv_positive_inclusion`: on a homogeneous class of degree $(0;b)$, $\Phi$ gives $(d,0)$, where $d$ is the corresponding class of degree $b$ for the deletion; in degree $(n+1;b)$ it gives $(0,\ l\otimes x_i^{n+1})$, where $l$ is the corresponding class for the link.
--   * `vertexStructureEquiv_X_smul`, `vertexStructureEquiv_C_smul`, `vertexStructureEquiv_rename_smul`: $\Phi(x_j\cdot x)=x_j\cdot\Phi(x)$ for $j\ne i$ and $\Phi(\lambda x)=\lambda\Phi(x)$, hence $\Phi$ is $S'$-linear: $\Phi(s\cdot x)=s\cdot\Phi(x)$ for $s\in S'$ acting on the source through $S'\hookrightarrow S$.
--   * `vertexStructureEquiv_mem_zero`, `vertexStructureEquiv_mem_positive`: $x$ is in the degree-$(0;b)$ piece iff $\Phi(x)=(d,0)$ for some $d$ in the degree-$b$ piece of $H^q_{\mathfrak m'}(\Bbbk[\operatorname{del}_\Delta(i)])$; $x$ is in the degree-$(n+1;b)$ piece iff $\Phi(x)=(0,\ l\otimes x_i^{n+1})$ for some $l$ in the degree-$b$ piece of $H^q_{\mathfrak m'}(\Bbbk[\operatorname{link}_\Delta(i)])$.
--   * `vertexStructure_piece_zero_equiv`, `vertexStructure_piece_positive_equiv`: $H^q_{\mathfrak p_i}(\Bbbk[\Delta])_{(0;b)}\cong H^q_{\mathfrak m'}(\Bbbk[\operatorname{del}_\Delta(i)])_b$ and $H^q_{\mathfrak p_i}(\Bbbk[\Delta])_{(c;b)}\cong H^q_{\mathfrak m'}(\Bbbk[\operatorname{link}_\Delta(i)])_b$ for $c\ge 1$, as $\Bbbk$-vector spaces.
--
--   Auxiliary results: `vertexStructure_induction` (induction over homogeneous classes of $x_i$-degree $0$ and $\ge 1$, using the vanishing in negative $x_i$-degree), elementwise forms of the $x_j$-compatibility of the published isomorphisms `zeroExtendedCechCohomologyIso` and `positiveExtendedCechCohomologyIso`, and short lemmas about linear equivalences (`linearEquiv_smul_zero_compat`, `linearEquiv_smul_add_compat`, `linearEquiv_map_add_smul_compat`, `iff_exists_of_injective`, `mem_supportCohomologyPiece_iff`).
-- source:
--   https://arxiv.org/abs/2609.02858v1 (Localized Persistent Commutative Algebra), Section 2, §2.3 "The structure theorem", Theorem 2.5 (structure of vertex-prime local cohomology) and its proof: the cohomology of the chain-level splitting of Lemma 2.3, its S'-linearity, and the multidegree formula.

import Definitions.hex_e6.hex_ed.Def_LPCA_VertexPrimeStructure_Inclusions_Defs
import Definitions.hex_1b.hex_dc.Def_LPCA_Solutions_LPCA_VertexTensorTarget_SixTwo20261211_Defs
import Definitions.hex_c4.hex_03.Def_LPCA_Solutions_LPCA_VertexModuleScalars_SixTwo20261211_Defs
import Definitions.hex_9d.hex_c9.Def_LPCA_Solutions_LPCA_VertexExponentAction_SixTwo20261211_Defs
import Definitions.hex_c2.hex_65.Def_LPCA_Solutions_LPCA_VertexSupportPieces_SixTwo20261211_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA.CanonicalVertex

open CategoryTheory TensorProduct

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem extendVertexDegree_eta (i : V) (a : V → ℤ) :
    extendVertexDegree i (a i) (a ∘ complementEmbedding i) = a := by
  funext v
  by_cases hv : v = i
  · subst hv; simp
  · have h := congrFun (extendVertexDegree_complement i (a i) (a ∘ complementEmbedding i))
      ⟨v, hv⟩
    simpa [complementEmbedding] using h

variable (k : Type u) [Field k]

/-- Induction over the homogeneous decomposition: an additive property holding on
every homogeneous class of vertex exponent `0` or `n + 1` holds everywhere. -/
theorem vertexStructure_induction (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    {P : supportCohomologyField k K (vertexSupport i) q → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hzero : ∀ (b : {v : V // v ≠ i} → ℤ) x,
      P (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
        (extendVertexDegree i 0 b) q x))
    (hpos : ∀ (n : ℕ) (b : {v : V // v ≠ i} → ℤ) x,
      P (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
        (extendVertexDegree i ((n : ℤ) + 1) b) q x)) :
    ∀ x, P x := by
  intro x
  have hx : x = (supportCohomologyDirectSumIso k rank K (vertexSupport i) q).inv
      ((supportCohomologyDirectSumIso k rank K (vertexSupport i) q).hom x) := by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  rw [hx]
  generalize (supportCohomologyDirectSumIso k rank K (vertexSupport i) q).hom x = z
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | of a w =>
    rcases lt_trichotomy (a i) 0 with hneg | hz | hp
    · have : Subsingleton (localizedCechCohomology k rank K (vertexSupport i) a q) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (negativeDegreeComplementCechCohomology_isZero k rank K i a q hneg)
      rw [Subsingleton.elim w 0, map_zero, map_zero]
      exact h0
    · have ha : extendVertexDegree i 0 (a ∘ complementEmbedding i) = a := by
        rw [← hz]; exact extendVertexDegree_eta i a
      revert w
      rw [← ha]
      intro w
      exact hzero _ w
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, a i = (n : ℤ) + 1 := ⟨(a i - 1).toNat, by omega⟩
      have ha : extendVertexDegree i ((n : ℤ) + 1) (a ∘ complementEmbedding i) = a := by
        rw [← hn]; exact extendVertexDegree_eta i a
      revert w
      rw [← ha]
      intro w
      exact hpos n _ w

noncomputable instance vertexTensorTargetFieldModule (K : Complex V) (i : V) (q : ℕ) :
    Module k (vertexTensorTargetModule k K i q) :=
  inferInstanceAs (Module k (deletionSupportField k K i q ×
    (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)))

/-- The structure isomorphism of Theorem 2.5. -/
noncomputable def vertexStructureEquiv (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ) :
    supportCohomologyField k K (vertexSupport i) q ≃ₗ[k] vertexTensorTargetModule k K i q :=
  (vertexSupportFieldEquiv k rank K i q).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl k (deletionSupportField k K i q))
      (copiesTensorPositiveEquiv k k (linkSupportField k K i q)))

theorem vertexStructureEquiv_zero_inclusion (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    vertexStructureEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i 0 b) q x) =
      ((supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q
          ((zeroExtendedCechCohomologyIso k rank K i b q).hom x), 0) :
        deletionSupportField k K i q × (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)) := by
  unfold vertexStructureEquiv
  rw [LinearEquiv.trans_apply, vertexSupportFieldEquiv_zero_inclusion]
  exact Prod.ext rfl (map_zero (copiesTensorPositiveEquiv k k (linkSupportField k K i q)))

theorem vertexStructureEquiv_positive_inclusion (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q n : ℕ) (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    vertexStructureEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i ((n : ℤ) + 1) b) q x) =
      ((0, supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q
          ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x) ⊗ₜ[k]
            positivePolynomialMonomial k n) :
        deletionSupportField k K i q × (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)) := by
  unfold vertexStructureEquiv
  rw [LinearEquiv.trans_apply, vertexSupportFieldEquiv_positive_inclusion]
  exact Prod.ext rfl (copiesTensorPositiveEquiv_lof k k (linkSupportField k K i q) n _)

theorem vertexTensorTarget_smul_apply (K : Complex V) (i : V) (q : ℕ)
    (s : MvPolynomial {v : V // v ≠ i} k) (y : vertexTensorTargetModule k K i q) :
    s • y = ((s • (y : deletionSupportField k K i q ×
        (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)).1,
      s • (y : deletionSupportField k K i q ×
        (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)).2) :
        deletionSupportField k K i q × (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)) :=
  rfl

theorem vertexTensorTarget_C_smul (K : Complex V) (i : V) (q : ℕ) (a : k)
    (y : vertexTensorTargetModule k K i q) :
    (MvPolynomial.C a : MvPolynomial {v : V // v ≠ i} k) • y = a • y := by
  rw [vertexTensorTarget_smul_apply]
  obtain ⟨d, t⟩ := y
  refine Prod.ext rfl ?_
  change (MvPolynomial.C a : MvPolynomial {v : V // v ≠ i} k) • t = a • t
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, smul_zero]
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | tmul l m =>
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl

theorem zeroExtendedCechCohomologyIso_variable_left (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
        (extendVertexDegree i 0 b) (extendVertexDegree i 0 b') j.1 q
        (extendVertexDegree_increment i 0 b b' j hab) ≫
        (zeroExtendedCechCohomologyIso k rank K i b' q).hom) x =
      (zeroExtendedCechCohomologyIso k rank K i b' q).hom
        (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
          (extendVertexDegree i 0 b) (extendVertexDegree i 0 b') j.1 q
          (extendVertexDegree_increment i 0 b b' j hab) x) :=
  ConcreteCategory.comp_apply _ _ x

theorem zeroExtendedCechCohomologyIso_variable_right (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    ((zeroExtendedCechCohomologyIso k rank K i b q).hom ≫
        localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b b' j q hab) x =
      localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b b' j q hab
        ((zeroExtendedCechCohomologyIso k rank K i b q).hom x) :=
  ConcreteCategory.comp_apply _ _ x

theorem zeroExtendedCechCohomologyIso_variable_middle (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
        (extendVertexDegree i 0 b) (extendVertexDegree i 0 b') j.1 q
        (extendVertexDegree_increment i 0 b b' j hab) ≫
        (zeroExtendedCechCohomologyIso k rank K i b' q).hom) x =
      ((zeroExtendedCechCohomologyIso k rank K i b q).hom ≫
        localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b b' j q hab) x :=
  ConcreteCategory.congr_hom (zeroExtendedCechCohomologyIso_variable k rank K i b b' j q hab) x

/-- Elementwise form of the compatibility of the vertex-exponent-zero isomorphism with
`x_j`. -/
theorem zeroExtendedCechCohomologyIso_variable_apply (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    (zeroExtendedCechCohomologyIso k rank K i b' q).hom
        (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
          (extendVertexDegree i 0 b) (extendVertexDegree i 0 b') j.1 q
          (extendVertexDegree_increment i 0 b b' j hab) x) =
      localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b b' j q hab
        ((zeroExtendedCechCohomologyIso k rank K i b q).hom x) :=
  (zeroExtendedCechCohomologyIso_variable_left k rank K i q b b' j hab x).symm.trans
    ((zeroExtendedCechCohomologyIso_variable_middle k rank K i q b b' j hab x).trans
      (zeroExtendedCechCohomologyIso_variable_right k rank K i q b b' j hab x))

theorem positiveExtendedCechCohomologyIso_variable_left (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q n : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
        (extendVertexDegree i ((n : ℤ) + 1) b) (extendVertexDegree i ((n : ℤ) + 1) b') j.1 q
        (extendVertexDegree_increment i ((n : ℤ) + 1) b b' j hab) ≫
        (positiveExtendedCechCohomologyIso k rank K i n b' q).hom) x =
      (positiveExtendedCechCohomologyIso k rank K i n b' q).hom
        (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
          (extendVertexDegree i ((n : ℤ) + 1) b) (extendVertexDegree i ((n : ℤ) + 1) b') j.1 q
          (extendVertexDegree_increment i ((n : ℤ) + 1) b b' j hab) x) :=
  ConcreteCategory.comp_apply _ _ x

theorem positiveExtendedCechCohomologyIso_variable_right (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q n : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    ((positiveExtendedCechCohomologyIso k rank K i n b q).hom ≫
        localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b b' j q hab) x =
      localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b b' j q hab
        ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x) :=
  ConcreteCategory.comp_apply _ _ x

theorem positiveExtendedCechCohomologyIso_variable_middle (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q n : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
        (extendVertexDegree i ((n : ℤ) + 1) b) (extendVertexDegree i ((n : ℤ) + 1) b') j.1 q
        (extendVertexDegree_increment i ((n : ℤ) + 1) b b' j hab) ≫
        (positiveExtendedCechCohomologyIso k rank K i n b' q).hom) x =
      ((positiveExtendedCechCohomologyIso k rank K i n b q).hom ≫
        localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b b' j q hab) x :=
  ConcreteCategory.congr_hom
    (positiveExtendedCechCohomologyIso_variable k rank K i n b b' j q hab) x

/-- Elementwise form of the compatibility of the positive-vertex-exponent isomorphism with
`x_j`. -/
theorem positiveExtendedCechCohomologyIso_variable_apply (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q n : ℕ) (b b' : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    (positiveExtendedCechCohomologyIso k rank K i n b' q).hom
        (localizedCechCohomologyVariableMap k rank K (vertexSupport i)
          (extendVertexDegree i ((n : ℤ) + 1) b) (extendVertexDegree i ((n : ℤ) + 1) b') j.1 q
          (extendVertexDegree_increment i ((n : ℤ) + 1) b b' j hab) x) =
      localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b b' j q hab
        ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x) :=
  (positiveExtendedCechCohomologyIso_variable_left k rank K i q n b b' j hab x).symm.trans
    ((positiveExtendedCechCohomologyIso_variable_middle k rank K i q n b b' j hab x).trans
      (positiveExtendedCechCohomologyIso_variable_right k rank K i q n b b' j hab x))

theorem vertexStructureEquiv_X_smul_zero (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (j : {v : V // v ≠ i}) (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    vertexStructureEquiv k rank K i q ((MvPolynomial.X j.1 : MvPolynomial V k) •
        supportCohomologyDegreeInclusion k rank K (vertexSupport i) (extendVertexDegree i 0 b) q x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) • vertexStructureEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i) (extendVertexDegree i 0 b) q x) := by
  classical
  let b' : {v : V // v ≠ i} → ℤ := fun v => b v + if v = j then 1 else 0
  have hab : ∀ v, b' v = b v + if v = j then 1 else 0 := fun v => rfl
  rw [supportCohomologyDegreeInclusion_variable k rank K (vertexSupport i) q _ _ j.1
    (extendVertexDegree_increment i 0 b b' j hab)]
  rw [vertexStructureEquiv_zero_inclusion, vertexStructureEquiv_zero_inclusion,
    vertexTensorTarget_smul_apply, zeroExtendedCechCohomologyIso_variable_apply k rank K i q b b' j hab x]
  have hv := supportCohomologyDegreeInclusion_variable k ((complementEmbedding i).trans rank)
    (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ q b b' j hab
    ((zeroExtendedCechCohomologyIso k rank K i b q).hom x)
  rw [← hv, smul_zero]

theorem vertexStructureEquiv_X_smul_positive (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q n : ℕ) (j : {v : V // v ≠ i}) (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    vertexStructureEquiv k rank K i q ((MvPolynomial.X j.1 : MvPolynomial V k) •
        supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i ((n : ℤ) + 1) b) q x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) • vertexStructureEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i ((n : ℤ) + 1) b) q x) := by
  classical
  let b' : {v : V // v ≠ i} → ℤ := fun v => b v + if v = j then 1 else 0
  have hab : ∀ v, b' v = b v + if v = j then 1 else 0 := fun v => rfl
  rw [supportCohomologyDegreeInclusion_variable k rank K (vertexSupport i) q _ _ j.1
    (extendVertexDegree_increment i ((n : ℤ) + 1) b b' j hab)]
  rw [vertexStructureEquiv_positive_inclusion, vertexStructureEquiv_positive_inclusion,
    vertexTensorTarget_smul_apply, positiveExtendedCechCohomologyIso_variable_apply k rank K i q n b b' j hab x]
  have hv := supportCohomologyDegreeInclusion_variable k ((complementEmbedding i).trans rank)
    (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ q b b' j hab
    ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x)
  rw [← hv, smul_zero, TensorProduct.smul_tmul']

omit [DecidableEq V] [Fintype V] in
theorem linearEquiv_smul_zero_compat {S S' M N : Type u} [Semiring S] [Semiring S']
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] [Module S M] [Module S' N]
    (Φ : M ≃ₗ[k] N) (p : S) (p' : S') : Φ (p • (0 : M)) = p' • Φ 0 := by
  rw [smul_zero, map_zero, smul_zero]

omit [DecidableEq V] [Fintype V] in
theorem linearEquiv_smul_add_compat {S S' M N : Type u} [Semiring S] [Semiring S']
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] [Module S M] [Module S' N]
    (Φ : M ≃ₗ[k] N) (p : S) (p' : S') (x y : M) (hx : Φ (p • x) = p' • Φ x)
    (hy : Φ (p • y) = p' • Φ y) : Φ (p • (x + y)) = p' • Φ (x + y) := by
  rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Compatibility of the structure isomorphism with each uninverted variable. -/
theorem vertexStructureEquiv_X_smul (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (j : {v : V // v ≠ i}) (x : supportCohomologyField k K (vertexSupport i) q) :
    vertexStructureEquiv k rank K i q ((MvPolynomial.X j.1 : MvPolynomial V k) • x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) • vertexStructureEquiv k rank K i q x := by
  induction x using vertexStructure_induction k rank K i q with
  | h0 => exact linearEquiv_smul_zero_compat k _ _ _
  | hadd x y hx hy => exact linearEquiv_smul_add_compat k _ _ _ x y hx hy
  | hzero b x => exact vertexStructureEquiv_X_smul_zero k rank K i q j b x
  | hpos n b x => exact vertexStructureEquiv_X_smul_positive k rank K i q n j b x

omit [Fintype V] in
theorem supportCohomologyField_C_smul (K : Complex V) (T : Finset V) (q : ℕ) (a : k)
    (x : supportCohomologyField k K T q) :
    (MvPolynomial.C a : MvPolynomial V k) • x = a • x := rfl

theorem vertexStructureEquiv_C_smul (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ) (a : k)
    (x : supportCohomologyField k K (vertexSupport i) q) :
    vertexStructureEquiv k rank K i q ((MvPolynomial.C a : MvPolynomial V k) • x) =
      (MvPolynomial.C a : MvPolynomial {v : V // v ≠ i} k) • vertexStructureEquiv k rank K i q x := by
  rw [supportCohomologyField_C_smul, vertexTensorTarget_C_smul]
  exact map_smul (vertexStructureEquiv k rank K i q) a x

omit [DecidableEq V] [Fintype V] in
theorem complementEmbedding_coe_apply (i : V) (j : {v : V // v ≠ i}) :
    complementEmbedding i j = j.1 := rfl

omit [DecidableEq V] [Fintype V] in
theorem linearEquiv_map_add_smul_compat {S S' M N : Type u} [Semiring S] [Semiring S']
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] [Module S M] [Module S' N]
    (Φ : M ≃ₗ[k] N) (g : S' → S) (hg : ∀ p r, g (p + r) = g p + g r) (p r : S')
    (hp : ∀ x, Φ (g p • x) = p • Φ x) (hr : ∀ x, Φ (g r • x) = r • Φ x) (x : M) :
    Φ (g (p + r) • x) = (p + r) • Φ x := by
  rw [hg, add_smul, map_add, hp, hr, add_smul]

theorem vertexStructureEquiv_rename_smul_add (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (p r : MvPolynomial {v : V // v ≠ i} k)
    (hp : ∀ x : supportCohomologyField k K (vertexSupport i) q,
      vertexStructureEquiv k rank K i q (MvPolynomial.rename (complementEmbedding i) p • x) =
        p • vertexStructureEquiv k rank K i q x)
    (hr : ∀ x : supportCohomologyField k K (vertexSupport i) q,
      vertexStructureEquiv k rank K i q (MvPolynomial.rename (complementEmbedding i) r • x) =
        r • vertexStructureEquiv k rank K i q x)
    (x : supportCohomologyField k K (vertexSupport i) q) :
    vertexStructureEquiv k rank K i q (MvPolynomial.rename (complementEmbedding i) (p + r) • x) =
      (p + r) • vertexStructureEquiv k rank K i q x :=
  linearEquiv_map_add_smul_compat k (vertexStructureEquiv k rank K i q)
    (MvPolynomial.rename (complementEmbedding i)) (map_add _) p r hp hr x

theorem vertexStructureEquiv_rename_smul_mul_X (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (p : MvPolynomial {v : V // v ≠ i} k) (j : {v : V // v ≠ i})
    (hp : ∀ x : supportCohomologyField k K (vertexSupport i) q,
      vertexStructureEquiv k rank K i q (MvPolynomial.rename (complementEmbedding i) p • x) =
        p • vertexStructureEquiv k rank K i q x)
    (x : supportCohomologyField k K (vertexSupport i) q) :
    vertexStructureEquiv k rank K i q
        (MvPolynomial.rename (complementEmbedding i) (p * MvPolynomial.X j) • x) =
      (p * MvPolynomial.X j) • vertexStructureEquiv k rank K i q x := by
  have h1 : MvPolynomial.rename (complementEmbedding i) (p * MvPolynomial.X j) • x =
      MvPolynomial.rename (complementEmbedding i) p •
        ((MvPolynomial.X j.1 : MvPolynomial V k) • x) := by
    rw [map_mul, MvPolynomial.rename_X, complementEmbedding_coe_apply, mul_smul]
  have h2 := hp ((MvPolynomial.X j.1 : MvPolynomial V k) • x)
  have h3 := vertexStructureEquiv_X_smul k rank K i q j x
  have h4 : p • vertexStructureEquiv k rank K i q ((MvPolynomial.X j.1 : MvPolynomial V k) • x) =
      (p * MvPolynomial.X j) • vertexStructureEquiv k rank K i q x := by
    rw [h3, mul_smul]
  rw [h1]
  exact h2.trans h4

/-- `S'`-linearity of the structure isomorphism. -/
theorem vertexStructureEquiv_rename_smul (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (s : MvPolynomial {v : V // v ≠ i} k)
    (x : supportCohomologyField k K (vertexSupport i) q) :
    vertexStructureEquiv k rank K i q (MvPolynomial.rename (complementEmbedding i) s • x) =
      s • vertexStructureEquiv k rank K i q x := by
  induction s using MvPolynomial.induction_on generalizing x with
  | C a =>
    rw [MvPolynomial.rename_C]
    exact vertexStructureEquiv_C_smul k rank K i q a x
  | add p r hp hr => exact vertexStructureEquiv_rename_smul_add k rank K i q p r hp hr x
  | mul_X p j hp => exact vertexStructureEquiv_rename_smul_mul_X k rank K i q p j hp x

omit [DecidableEq V] [Fintype V] in
theorem iff_exists_of_injective {A B D M N : Type u} (Φ : M → N) (hΦ : Function.Injective Φ)
    (ι : A → M) (ι' : B → D) (f : A → B) (g : B → A) (hfg : ∀ z, f (g z) = z) (J : D → N)
    (h : ∀ y, Φ (ι y) = J (ι' (f y))) (PM : M → Prop) (PD : D → Prop)
    (hPM : ∀ x, PM x ↔ ∃ y, ι y = x) (hPD : ∀ d, PD d ↔ ∃ z, ι' z = d) (x : M) :
    PM x ↔ ∃ d, PD d ∧ Φ x = J d := by
  rw [hPM]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨ι' (f y), (hPD _).2 ⟨f y, rfl⟩, h y⟩
  · rintro ⟨d, hd, hx⟩
    obtain ⟨z, rfl⟩ := (hPD d).1 hd
    refine ⟨g z, hΦ ?_⟩
    rw [h, hfg, hx]

omit [Fintype V] in
theorem mem_supportCohomologyPiece_iff [Fintype V] (rank : V ↪ ℕ) (K : Complex V) (T : Finset V)
    (a : V → ℤ) (q : ℕ) (x : supportCohomologyField k K T q) :
    x ∈ supportCohomologyPiece k rank K T a q ↔
      ∃ y, supportCohomologyDegreeInclusion k rank K T a q y = x :=
  LinearMap.mem_range

theorem zeroExtendedCechCohomologyIso_inv_apply (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q : ℕ) (b : {v : V // v ≠ i} → ℤ)
    (z : localizedCechCohomology k ((complementEmbedding i).trans rank)
      (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q) :
    (zeroExtendedCechCohomologyIso k rank K i b q).hom
      ((zeroExtendedCechCohomologyIso k rank K i b q).inv z) = z :=
  Iso.inv_hom_id_apply _ z

theorem positiveExtendedCechCohomologyIso_inv_apply (rank : V ↪ ℕ) (K : Complex V) (i : V)
    (q n : ℕ) (b : {v : V // v ≠ i} → ℤ)
    (z : localizedCechCohomology k ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q) :
    (positiveExtendedCechCohomologyIso k rank K i n b q).hom
      ((positiveExtendedCechCohomologyIso k rank K i n b q).inv z) = z :=
  Iso.inv_hom_id_apply _ z

/-- The degree-`(0;b)` piece corresponds to the degree-`b` deletion piece. -/
theorem vertexStructureEquiv_mem_zero (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ) (x : supportCohomologyField k K (vertexSupport i) q) :
    x ∈ supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i 0 b) q ↔
      ∃ d ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q,
        vertexStructureEquiv k rank K i q x =
          ((d, 0) : deletionSupportField k K i q ×
            (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)) :=
  iff_exists_of_injective (vertexStructureEquiv k rank K i q)
    (vertexStructureEquiv k rank K i q).injective _ _ _ _
    (zeroExtendedCechCohomologyIso_inv_apply k rank K i q b)
    (fun d => ((d, 0) : deletionSupportField k K i q ×
      (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)))
    (vertexStructureEquiv_zero_inclusion k rank K i q b)
    (fun x => x ∈ supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i 0 b) q)
    (fun d => d ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q)
    (mem_supportCohomologyPiece_iff k rank K _ _ q)
    (mem_supportCohomologyPiece_iff k _ _ _ b q) x

/-- The degree-`(n+1;b)` piece corresponds to the degree-`b` link piece times `x_i^{n+1}`. -/
theorem vertexStructureEquiv_mem_positive (rank : V ↪ ℕ) (K : Complex V) (i : V) (q n : ℕ)
    (b : {v : V // v ≠ i} → ℤ) (x : supportCohomologyField k K (vertexSupport i) q) :
    x ∈ supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i ((n : ℤ) + 1) b) q ↔
      ∃ l ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q,
        vertexStructureEquiv k rank K i q x =
          ((0, l ⊗ₜ[k] positivePolynomialMonomial k n) : deletionSupportField k K i q ×
            (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)) :=
  iff_exists_of_injective (vertexStructureEquiv k rank K i q)
    (vertexStructureEquiv k rank K i q).injective _ _ _ _
    (positiveExtendedCechCohomologyIso_inv_apply k rank K i q n b)
    (fun l => ((0, l ⊗ₜ[k] positivePolynomialMonomial k n) : deletionSupportField k K i q ×
      (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k)))
    (vertexStructureEquiv_positive_inclusion k rank K i q n b)
    (fun x => x ∈ supportCohomologyPiece k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q)
    (fun l => l ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q)
    (mem_supportCohomologyPiece_iff k rank K _ _ q)
    (mem_supportCohomologyPiece_iff k _ _ _ b q) x

/-- `H^q_{p_i}(k[Δ])_{(0;b)} ≅ H^q_{m'}(k[del_Δ(i)])_b`. -/
theorem vertexStructure_piece_zero_equiv (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ) :
    Nonempty (supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i 0 b) q ≃ₗ[k]
      supportCohomologyPiece k ((complementEmbedding i).trans rank)
        (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q) :=
  ⟨(supportCohomologyPieceIso k rank K (vertexSupport i) (extendVertexDegree i 0 b) q ≪≫
      zeroExtendedCechCohomologyIso k rank K i b q ≪≫
      (supportCohomologyPieceIso k ((complementEmbedding i).trans rank)
        (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q).symm).toLinearEquiv⟩

/-- `H^q_{p_i}(k[Δ])_{(c;b)} ≅ H^q_{m'}(k[link_Δ(i)])_b` for `c ≥ 1`. -/
theorem vertexStructure_piece_positive_equiv (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (c : ℤ) (hc : 1 ≤ c) (b : {v : V // v ≠ i} → ℤ) :
    Nonempty (supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i c b) q ≃ₗ[k]
      supportCohomologyPiece k ((complementEmbedding i).trans rank)
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : ℤ) + 1 := ⟨(c - 1).toNat, by omega⟩
  exact ⟨(supportCohomologyPieceIso k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q ≪≫
      positiveExtendedCechCohomologyIso k rank K i n b q ≪≫
      (supportCohomologyPieceIso k ((complementEmbedding i).trans rank)
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q).symm).toLinearEquiv⟩

end LPCA.CanonicalVertex


