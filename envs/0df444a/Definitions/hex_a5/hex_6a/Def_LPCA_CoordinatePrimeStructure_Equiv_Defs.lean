-- Prove2me | Definitions.hex_a5.hex_6a.Def_LPCA_CoordinatePrimeStructure_Equiv_Defs
-- name    : LPCA_CoordinatePrimeStructure_Equiv_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-13T15:57:15.904587+00:00
-- url     : https://prove2.me/theorems/a56a7622-7d0f-5b29-83f2-c903bf221f2d
-- title:
--   Theorem 6.2 — $S_T$-linearity, multidegree pieces and the $x_u$-action
-- statement:
--   # Coordinate-prime structure theorem: module structure, multidegrees and the $x_u$-action
--
--   Notation is as in Theorem 6.2: $\Delta$ is a simplicial complex on a finite vertex set $V$, $\Bbbk$ a field, $U\subseteq V$, $T=V\setminus U$, $\mathfrak p_U=(x_t:t\in T)$, $S_T=\Bbbk[x_t:t\in T]$, $\mathfrak m_T=(x_t:t\in T)$, $\Gamma_A(\Delta)=\{\tau\subseteq T:A\cup\tau\in\Delta\}$ and $M_A$ is the span of the $U$-monomials with positive support exactly $A$. Let
--   $$\Phi:\ H^q_{\mathfrak p_U}(\Bbbk[\Delta])\xrightarrow{\ \cong\ }\bigoplus_{A\subseteq U}H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_A(\Delta)]\bigr)\otimes_\Bbbk M_A$$
--   be the $\Bbbk$-linear structure isomorphism constructed from the Čech complex on the $T$-variables.
--
--   This file proves the properties of $\Phi$ asserted in Theorem 6.2.
--
--   1. **$S_T$-linearity.** For $s\in S_T$, viewed in $S$ through $x_t\mapsto x_t$, and every class $\xi$, $\Phi(s\,\xi)=s\,\Phi(\xi)$, where $S_T$ acts on the target through the first tensor factor.
--   2. **Multidegrees.** If $a\in\mathbb Z^V$ has a negative $U$-coordinate, the degree-$a$ piece of $H^q_{\mathfrak p_U}(\Bbbk[\Delta])$ is zero. For $c\in\mathbb N^U$ and $b\in\mathbb Z^T$, $\Phi$ maps the degree-$(c;b)$ piece onto
--   $$H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_{\operatorname{supp}_+(c)}(\Delta)]\bigr)_b\otimes x^c,$$
--   and consequently
--   $$H^q_{\mathfrak p_U}(\Bbbk[\Delta])_{(c;b)}\cong H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_{\operatorname{supp}_+(c)}(\Delta)]\bigr)_b$$
--   as $\Bbbk$-vector spaces.
--   3. **The action of an uninverted variable.** Let $u\in U$, $A\subseteq U$, $h\in H^q_{\mathfrak m_T}(\Bbbk[\Gamma_A(\Delta)])$ and $m\in M_A$. Then
--   $$\Phi\bigl(x_u\cdot\Phi^{-1}(h\otimes m)\bigr)=\rho_{A,A\cup\{u\}}(h)\otimes x_u m\quad\text{in the }(A\cup\{u\})\text{-summand},$$
--   where $\rho_{A,B}:H^q_{\mathfrak m_T}(\Bbbk[\Gamma_A(\Delta)])\to H^q_{\mathfrak m_T}(\Bbbk[\Gamma_B(\Delta)])$ is the map induced by the surjection $\Bbbk[\Gamma_A(\Delta)]\twoheadrightarrow\Bbbk[\Gamma_B(\Delta)]$ for $A\subseteq B$. When $u\in A$ this reads $\Phi(x_u\cdot\Phi^{-1}(h\otimes m))=h\otimes x_u m$ in the $A$-summand, the exponent shift of Theorem 6.2(i); when $u\notin A$ it is the attachment map of Theorem 6.2(ii).
--
--   The proofs reduce, through an induction over homogeneous classes, to the chain-level identifications of the preceding bundle: inverted variables act on the $\Gamma$-factor degree by degree, and an uninverted variable $x_u$ sends the monomial basis vector $x^c$ of $M_{\operatorname{supp}_+(c)}$ to $x^{c+e_u}$ while acting on the $\Gamma$-factor by restriction. Two auxiliary maps $m\mapsto\Phi(x_u\cdot\Phi^{-1}(h\otimes m))$ and $m\mapsto\rho_{A,A\cup\{u\}}(h)\otimes x_u m$ are introduced and compared on the monomial basis of $M_A$.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Section 6, §6.1, Theorem 6.2: the S_T-module isomorphism H^q_{p_U}(k[Δ]) ≅ ⊕_{A⊆U} H^q_{m_T}(k[Γ_A(Δ)]) ⊗_k M_A, the multidegree formula H^q_{p_U}(k[Δ])_{(c;b)} ≅ H^q_{m_T}(k[Γ_A(Δ)])_b for c ∈ N^U, A = supp_+(c), and 0 for c ∉ N^U, and items (i) (u ∈ A: exponent shift within the A-summand) and (ii) (u ∉ A: the map to the A∪{u}-summand induced by k[Γ_A(Δ)] ↠ k[Γ_{A∪{u}}(Δ)]). Proves these properties for the structure isomorphism coordinateStructureEquiv of LPCA_CoordinatePrimeStructure_Uninverted_Defs; together with the published Boolean-square lemma coordinateAttachmentMap_square they give LPCA.coordinatePrimeStructureTheorem.

import Definitions.hex_c0.hex_16.Def_LPCA_CoordinatePrimeStructure_Uninverted_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

universe u

section


open CategoryTheory TensorProduct


variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem coordinateStructureEquiv_complementVariable_inclusion (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ)
    (j : {v : V // v ∉ U})
    (x : localizedCechCohomology k rank K (coordinateCechSupport U)
      (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q) :
    coordinateStructureEquiv k rank K U q ((MvPolynomial.X j.1 : MvPolynomial V k) •
        supportCohomologyDegreeInclusion k rank K (coordinateCechSupport U)
          (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ∉ U} k) •
        coordinateStructureEquiv k rank K U q
          (supportCohomologyDegreeInclusion k rank K (coordinateCechSupport U)
            (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q x) := by
  let b' : {v : V // v ∉ U} → ℤ := fun v => b v + if v = j then 1 else 0
  have hab : ∀ v, b' v = b v + if v = j then 1 else 0 := fun v => rfl
  rw [supportCohomologyDegreeInclusion_variable k rank K (coordinateCechSupport U) q _ _ j.1
    (extendCoordinateDegree_increment U (fun v => (c v : ℤ)) b b' j hab) x]
  rw [coordinateStructureEquiv_inclusion, coordinateStructureEquiv_inclusion]
  rw [coordinateTensorTarget_smul_lof]
  rw [supportCohomologyDegreeInclusion_variable k ((coordinateComplementEmbedding U).trans rank)
    (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ q b b' j hab]
  have key := ConcreteCategory.congr_hom
    (coordinateStructureCohomologyIso_variable k rank K U q c b b' j hab) x
  simp only [ConcreteCategory.comp_apply] at key
  rw [key]

theorem coordinateStructureEquiv_X_smul (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (j : {v : V // v ∉ U})
    (x : supportCohomologyField k K (coordinateCechSupport U) q) :
    coordinateStructureEquiv k rank K U q ((MvPolynomial.X j.1 : MvPolynomial V k) • x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ∉ U} k) • coordinateStructureEquiv k rank K U q x := by
  revert x
  refine coordinateStructure_induction k rank K U q ?_ ?_ ?_
  · rw [smul_zero, map_zero, smul_zero]
  · intro x y hx hy
    rw [smul_add, map_add, hx, hy, map_add, smul_add]
  · intro c b x
    exact coordinateStructureEquiv_complementVariable_inclusion k rank K U q c b j x

/-- `S_T`-linearity of the structure isomorphism. -/
theorem coordinateStructureEquiv_rename_smul (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (s : MvPolynomial {v : V // v ∉ U} k)
    (x : supportCohomologyField k K (coordinateCechSupport U) q) :
    coordinateStructureEquiv k rank K U q
        (MvPolynomial.rename (coordinateComplementEmbedding U) s • x) =
      s • coordinateStructureEquiv k rank K U q x := by
  induction s using MvPolynomial.induction_on generalizing x with
  | C a =>
    rw [MvPolynomial.rename_C, coordinateTensorTarget_C_smul]
    exact map_smul (coordinateStructureEquiv k rank K U q) a x
  | add p r hp hr =>
    rw [map_add, add_smul, map_add, hp, hr, add_smul]
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.rename_X, mul_smul, hp, mul_smul]
    exact congrArg (fun y => p • y) (coordinateStructureEquiv_X_smul k rank K U q n x)

theorem coordinateTensorLeg_injective (K : Complex V) (U : Finset V) (q : ℕ)
    (c : {v : V // v ∈ U} → ℕ) : Function.Injective (coordinateTensorLeg k K U q c) := by
  intro h h' hh
  rw [coordinateTensorLeg_apply, coordinateTensorLeg_apply] at hh
  have h1 := congrArg (DirectSum.component k (Set.Iic U) (coordinateTensorSummand k K U q)
    ⟨coordinateExponentSupport U c, coordinateExponentSupport_subset U c⟩) hh
  simp only [DirectSum.component.lof_self] at h1
  have h2 := (copiesTensorCoordinateEquiv_lof k k
    (coordinateGammaSupportField k K U (coordinateExponentSupport U c) q) U
    (coordinateExponentSupport U c) ⟨c, rfl⟩ h).trans (h1.trans
      (copiesTensorCoordinateEquiv_lof k k
        (coordinateGammaSupportField k K U (coordinateExponentSupport U c) q) U
        (coordinateExponentSupport U c) ⟨c, rfl⟩ h').symm)
  have h3 := congrArg (DirectSum.component k _
    (fun _ => coordinateGammaSupportField k K U (coordinateExponentSupport U c) q) ⟨c, rfl⟩)
    ((copiesTensorCoordinateEquiv k k _ U _).injective h2)
  simpa only [DirectSum.component.lof_self] using h3

theorem coordinateStructureEquiv_piece (rank : V ↪ ℕ) (K : Complex V) (U : Finset V)
    (q : ℕ) (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ) :
    (supportCohomologyPiece k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q).map
        (coordinateStructureEquiv k rank K U q).toLinearMap =
      coordinateTensorTargetPiece k rank K U q c b := by
  ext y
  simp only [Submodule.mem_map, supportCohomologyPiece, LinearMap.mem_range,
    coordinateTensorTargetPiece]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨(coordinateStructureCohomologyIso k rank K U q c b).hom x, rfl⟩,
      (coordinateStructureEquiv_inclusion k rank K U q c b x).symm⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨_, ⟨(coordinateStructureCohomologyIso k rank K U q c b).inv w, rfl⟩, ?_⟩
    change coordinateStructureEquiv k rank K U q _ = _
    rw [coordinateStructureEquiv_inclusion, Iso.inv_hom_id_apply]
    rfl

theorem coordinateStructure_piece_negative (rank : V ↪ ℕ) (K : Complex V) (U : Finset V)
    (q : ℕ) (a : V → ℤ) (ha : ∃ v ∈ U, a v < 0) :
    supportCohomologyPiece k rank K (coordinateCechSupport U) a q = ⊥ := by
  have hs := coordinateStructure_hzero k rank K U q a (by
    intro h
    obtain ⟨v, hv, hneg⟩ := ha
    exact absurd (h v hv) (not_le.mpr hneg))
  rw [supportCohomologyPiece, LinearMap.range_eq_bot]
  ext x
  rw [Subsingleton.elim x 0, map_zero]
  rfl

theorem coordinateStructure_piece_equiv (rank : V ↪ ℕ) (K : Complex V) (U : Finset V)
    (q : ℕ) (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ) :
    Nonempty (supportCohomologyPiece k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q ≃ₗ[k]
      supportCohomologyPiece k ((coordinateComplementEmbedding U).trans rank)
        (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q) :=
  ⟨((Submodule.equivMapOfInjective (coordinateStructureEquiv k rank K U q).toLinearMap
      (coordinateStructureEquiv k rank K U q).injective _).trans
    (LinearEquiv.ofEq _ _ (coordinateStructureEquiv_piece k rank K U q c b))).trans
    (Submodule.equivMapOfInjective (coordinateTensorLeg k K U q c)
      (coordinateTensorLeg_injective k K U q c) _).symm⟩


end

section


open CategoryTheory TensorProduct


variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem coordinateMonomial_mem (U A : Finset V)
    (c : {c : {v : V // v ∈ U} → ℕ // coordinateExponentSupport U c = A}) :
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c.1) (1 : k) ∈
      coordinateMonomialSpace k U A := by
  classical
  rw [coordinateMonomialSpace, MvPolynomial.mem_restrictSupport_iff,
    MvPolynomial.support_monomial, if_neg one_ne_zero]
  intro d hd
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hd
  subst hd
  simpa using c.2

theorem coordinateMonomialBasis_eq (U A : Finset V)
    (c : {c : {v : V // v ∈ U} → ℕ // coordinateExponentSupport U c = A}) :
    coordinateMonomialBasis k U A c =
      ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c.1) 1, coordinateMonomial_mem k U A c⟩ := by
  rw [Module.Basis.apply_eq_iff]
  ext i
  unfold coordinateMonomialBasis
  rw [Module.Basis.repr_reindex_apply]
  change (Finsupp.supportedEquivFinsupp _ ⟨_, _⟩) _ = _
  rw [Finsupp.supportedEquivFinsupp_apply_apply]
  change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm i.1)
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c.1) (1 : k)) = _
  rw [MvPolynomial.coeff_monomial, Finsupp.single_apply]
  by_cases h : c = i
  · subst h; simp
  · have h' : Finsupp.equivFunOnFinite.symm c.1 ≠ Finsupp.equivFunOnFinite.symm i.1 :=
      fun he => h (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he))
    rw [if_neg h', if_neg h]

theorem coordinateMonomialMul_basis (U : Finset V) (c c' : {v : V // v ∈ U} → ℕ)
    (u : {v : V // v ∈ U}) (hcc : ∀ v, c' v = c v + if v = u then 1 else 0) :
    ((coordinateMonomialMul k U (coordinateExponentSupport U c)
        (insert u.1 (coordinateExponentSupport U c)) u rfl
        (coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩) :
          coordinateMonomialSpace k U _) : MvPolynomial {v : V // v ∈ U} k) =
      ((coordinateMonomialBasis k U (coordinateExponentSupport U c') ⟨c', rfl⟩ :
          coordinateMonomialSpace k U _) : MvPolynomial {v : V // v ∈ U} k) := by
  rw [coordinateMonomialMul_apply, coordinateMonomialBasis_eq, coordinateMonomialBasis_eq]
  change MvPolynomial.monomial (Finsupp.single u 1) (1 : k) *
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) 1 =
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c') 1
  rw [MvPolynomial.monomial_mul, one_mul]
  have he : Finsupp.single u 1 + Finsupp.equivFunOnFinite.symm c =
      Finsupp.equivFunOnFinite.symm c' := by
    ext v
    simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm, hcc v]
    by_cases hv : v = u
    · subst hv; simp [add_comm]
    · rw [if_neg (Ne.symm hv), if_neg hv]; simp
  rw [he]

theorem coordinateStructureEquiv_uninverted_inclusion (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c c' : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ)
    (u : {v : V // v ∈ U}) (hcc : ∀ v, c' v = c v + if v = u then 1 else 0)
    (x : localizedCechCohomology k rank K (coordinateCechSupport U)
      (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q) :
    coordinateStructureEquiv k rank K U q ((MvPolynomial.X u.1 : MvPolynomial V k) •
        supportCohomologyDegreeInclusion k rank K (coordinateCechSupport U)
          (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q x) =
      DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
        ⟨coordinateExponentSupport U c', coordinateExponentSupport_subset U c'⟩
        (supportCohomologyFieldRestriction k
            (coordinateComplementComplex_faces_antitone K U
              (coordinateExponentSupport_increment_subset U c c' u hcc)) Finset.univ q
            (supportCohomologyDegreeInclusion k ((coordinateComplementEmbedding U).trans rank)
              (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q
              ((coordinateStructureCohomologyIso k rank K U q c b).hom x)) ⊗ₜ[k]
          coordinateMonomialBasis k U (coordinateExponentSupport U c') ⟨c', rfl⟩) := by
  rw [supportCohomologyDegreeInclusion_variable k rank K (coordinateCechSupport U) q _ _ u.1
    (extendCoordinateDegree_increment_vertex U c c' b u hcc) x, coordinateStructureEquiv_inclusion]
  have key := ConcreteCategory.congr_hom
    (coordinateStructureCohomologyIso_uninverted k rank K U q c c' b u hcc) x
  simp only [ConcreteCategory.comp_apply] at key
  rw [key]
  have key2 := ConcreteCategory.congr_hom
    (supportCohomologyDegreeInclusion_restriction k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex_faces_antitone K U
        (coordinateExponentSupport_increment_subset U c c' u hcc)) Finset.univ b q)
    ((coordinateStructureCohomologyIso k rank K U q c b).hom x)
  simp only [ConcreteCategory.comp_apply] at key2
  rw [← key2]

theorem coordinateTensorTarget_lof_transport (K : Complex V) (U : Finset V) (q : ℕ)
    (A D₁ D₂ : Finset V) (h₁₂ : D₁ = D₂) (hD₁ : D₁ ∈ Set.Iic U) (hD₂ : D₂ ∈ Set.Iic U)
    (h₁ : A ⊆ D₁) (h₂ : A ⊆ D₂) (y : coordinateGammaSupportField k K U A q)
    (m₁ : coordinateMonomialSpace k U D₁) (m₂ : coordinateMonomialSpace k U D₂)
    (hm : (m₁ : MvPolynomial {v : V // v ∈ U} k) = m₂) :
    DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨D₁, hD₁⟩
        (supportCohomologyFieldRestriction k (coordinateComplementComplex_faces_antitone K U h₁)
          Finset.univ q y ⊗ₜ[k] m₁) =
      DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨D₂, hD₂⟩
        (supportCohomologyFieldRestriction k (coordinateComplementComplex_faces_antitone K U h₂)
          Finset.univ q y ⊗ₜ[k] m₂) := by
  subst h₁₂
  obtain rfl : m₁ = m₂ := Subtype.ext hm
  rfl


end

section


open CategoryTheory TensorProduct


variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem supportCohomologyDegreeInclusion_eq_of {W : Type u} [DecidableEq W] [Fintype W]
    (rank : W ↪ ℕ) (K : Complex W) (T : Finset W) (a : W → ℤ) (q : ℕ)
    (x : localizedCechCohomology k rank K T a q) :
    (supportCohomologyDirectSumIso k rank K T q).inv
        (DirectSum.of (fun a => localizedCechCohomology k rank K T a q) a x) =
      supportCohomologyDegreeInclusion k rank K T a q x :=
  rfl

theorem supportCohomologyField_X_smul_comm (K : Complex V) (T : Finset V) (q : ℕ) (j : V) (a : k)
    (y : supportCohomologyField k K T q) :
    (MvPolynomial.X j : MvPolynomial V k) • (a • y) = a • ((MvPolynomial.X j : MvPolynomial V k) • y) := by
  change (MvPolynomial.X j : MvPolynomial V k) • ((MvPolynomial.C a : MvPolynomial V k) • y) =
    (MvPolynomial.C a : MvPolynomial V k) • ((MvPolynomial.X j : MvPolynomial V k) • y)
  rw [← mul_smul, mul_comm, mul_smul]

/-- `m ↦ Φ (x_u · Φ⁻¹ (h ⊗ m))` on the summand `A`. -/
noncomputable def coordinateActionLeft (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ)
    (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U)
    (h : coordinateGammaSupportField k K U A q) :
    coordinateMonomialSpace k U A →ₗ[k] coordinateTensorTargetModule k K U q where
  toFun m := coordinateStructureEquiv k rank K U q ((MvPolynomial.X u.1 : MvPolynomial V k) •
    (coordinateStructureEquiv k rank K U q).symm
      (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩ (h ⊗ₜ[k] m)))
  map_add' m₁ m₂ := by
    simp only [TensorProduct.tmul_add, map_add, smul_add]
  map_smul' a m := by
    simp only [TensorProduct.tmul_smul, map_smul, RingHom.id_apply]
    rw [supportCohomologyField_X_smul_comm, map_smul]

theorem coordinateActionLeft_apply (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ)
    (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U)
    (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A) :
    coordinateActionLeft k rank K U q u A hA h m =
      coordinateStructureEquiv k rank K U q ((MvPolynomial.X u.1 : MvPolynomial V k) •
        (coordinateStructureEquiv k rank K U q).symm
          (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩ (h ⊗ₜ[k] m))) :=
  rfl

/-- `m ↦ attach(h) ⊗ x_u m` in the summand `A ∪ {u}`. -/
noncomputable def coordinateActionRight (K : Complex V) (U : Finset V) (q : ℕ)
    (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U)
    (h : coordinateGammaSupportField k K U A q) :
    coordinateMonomialSpace k U A →ₗ[k] coordinateTensorTargetModule k K U q where
  toFun m := DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
    ⟨insert u.1 A, Set.mem_Iic.mpr (Finset.insert_subset u.2 (Set.mem_Iic.mp hA))⟩
    (supportCohomologyFieldRestriction k
        (coordinateComplementComplex_faces_antitone K U (Finset.subset_insert u.1 A))
        Finset.univ q h ⊗ₜ[k]
      coordinateMonomialMul k U A (insert u.1 A) u rfl m)
  map_add' m₁ m₂ := by
    simp only [map_add, TensorProduct.tmul_add]
  map_smul' a m := by
    simp only [map_smul, TensorProduct.tmul_smul, RingHom.id_apply]

theorem coordinateActionRight_apply (K : Complex V) (U : Finset V) (q : ℕ)
    (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U)
    (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A) :
    coordinateActionRight k K U q u A hA h m =
      DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
        ⟨insert u.1 A, Set.mem_Iic.mpr (Finset.insert_subset u.2 (Set.mem_Iic.mp hA))⟩
        (supportCohomologyFieldRestriction k
            (coordinateComplementComplex_faces_antitone K U (Finset.subset_insert u.1 A))
            Finset.univ q h ⊗ₜ[k]
          coordinateMonomialMul k U A (insert u.1 A) u rfl m) :=
  rfl

theorem coordinateAction_basis (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ)
    (u : {v : V // v ∈ U}) (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ)
    (hA : coordinateExponentSupport U c ∈ Set.Iic U)
    (w : localizedCechCohomology k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q) :
    coordinateActionLeft k rank K U q u _ hA
        (supportCohomologyDegreeInclusion k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q w)
        (coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩) =
      coordinateActionRight k K U q u _ hA
        (supportCohomologyDegreeInclusion k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q w)
        (coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩) := by
  let c' : {v : V // v ∈ U} → ℕ := fun v => c v + if v = u then 1 else 0
  have hcc : ∀ v, c' v = c v + if v = u then 1 else 0 := fun v => rfl
  have hw : (coordinateStructureCohomologyIso k rank K U q c b).hom
      ((coordinateStructureCohomologyIso k rank K U q c b).inv w) = w :=
    Iso.inv_hom_id_apply _ _
  have hs : (coordinateStructureEquiv k rank K U q).symm
      (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨_, hA⟩
        (supportCohomologyDegreeInclusion k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q w ⊗ₜ[k]
          coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩)) =
      supportCohomologyDegreeInclusion k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q
        ((coordinateStructureCohomologyIso k rank K U q c b).inv w) := by
    rw [LinearEquiv.symm_apply_eq, coordinateStructureEquiv_inclusion, hw]
  rw [coordinateActionLeft_apply, coordinateActionRight_apply, hs,
    coordinateStructureEquiv_uninverted_inclusion k rank K U q c c' b u hcc, hw]
  exact coordinateTensorTarget_lof_transport k K U q (coordinateExponentSupport U c)
    (coordinateExponentSupport U c') (insert u.1 (coordinateExponentSupport U c))
    (coordinateExponentSupport_increment U c c' u hcc)
    (coordinateExponentSupport_subset U c')
    (Set.mem_Iic.mpr (Finset.insert_subset u.2 (Set.mem_Iic.mp hA)))
    (coordinateExponentSupport_increment_subset U c c' u hcc)
    (Finset.subset_insert u.1 _)
    (supportCohomologyDegreeInclusion k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q w)
    (coordinateMonomialBasis k U (coordinateExponentSupport U c') ⟨c', rfl⟩)
    (coordinateMonomialMul k U _ (insert u.1 (coordinateExponentSupport U c)) u rfl
      (coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩))
    (coordinateMonomialMul_basis k U c c' u hcc).symm

theorem coordinateStructureEquiv_uninverted_action (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U)
    (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A) :
    coordinateStructureEquiv k rank K U q ((MvPolynomial.X u.1 : MvPolynomial V k) •
        (coordinateStructureEquiv k rank K U q).symm
          (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩ (h ⊗ₜ[k] m))) =
      DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
        ⟨insert u.1 A, Set.mem_Iic.mpr (Finset.insert_subset u.2 (Set.mem_Iic.mp hA))⟩
        (supportCohomologyFieldRestriction k
            (coordinateComplementComplex_faces_antitone K U (Finset.subset_insert u.1 A))
            Finset.univ q h ⊗ₜ[k]
          coordinateMonomialMul k U A (insert u.1 A) u rfl m) := by
  rw [← coordinateActionLeft_apply, ← coordinateActionRight_apply]
  suffices hL : coordinateActionLeft k rank K U q u A hA h = coordinateActionRight k K U q u A hA h by
    rw [hL]
  have hh : h = (supportCohomologyDirectSumIso k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex K U A) Finset.univ q).inv
      ((supportCohomologyDirectSumIso k ((coordinateComplementEmbedding U).trans rank)
        (coordinateComplementComplex K U A) Finset.univ q).hom h) := by
    rw [Iso.hom_inv_id_apply]
  rw [hh]
  generalize (supportCohomologyDirectSumIso k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex K U A) Finset.univ q).hom h = z
  induction z using DirectSum.induction_on with
  | zero =>
    apply LinearMap.ext
    intro m
    rw [coordinateActionLeft_apply, coordinateActionRight_apply]
    simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
  | add z₁ z₂ h₁ h₂ =>
    apply LinearMap.ext
    intro m
    have e₁ := LinearMap.congr_fun h₁ m
    have e₂ := LinearMap.congr_fun h₂ m
    rw [coordinateActionLeft_apply, coordinateActionRight_apply] at e₁ e₂ ⊢
    simp only [map_add, TensorProduct.add_tmul, smul_add] at e₁ e₂ ⊢
    rw [e₁, e₂]
  | of b w =>
    apply (coordinateMonomialBasis k U A).ext
    rintro ⟨c, hc⟩
    subst hc
    rw [supportCohomologyDegreeInclusion_eq_of]
    have hb := coordinateAction_basis k rank K U q u c b hA w
    rw [hb]

theorem coordinateStructureEquiv_uninverted_action_mem (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U)
    (hu : u.1 ∈ A) (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A) :
    coordinateStructureEquiv k rank K U q ((MvPolynomial.X u.1 : MvPolynomial V k) •
        (coordinateStructureEquiv k rank K U q).symm
          (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩ (h ⊗ₜ[k] m))) =
      DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩
        (h ⊗ₜ[k] coordinateMonomialMul k U A A u (Finset.insert_eq_of_mem hu) m) := by
  rw [coordinateStructureEquiv_uninverted_action]
  rw [coordinateTensorTarget_lof_transport k K U q A (insert u.1 A) A (Finset.insert_eq_of_mem hu)
    _ hA (Finset.subset_insert _ _) (Finset.Subset.refl A) h _
    (coordinateMonomialMul k U A A u (Finset.insert_eq_of_mem hu) m) rfl]
  have hid := ConcreteCategory.congr_hom (coordinateAttachmentMap_refl k K U A q) h
  change supportCohomologyFieldRestriction k
    (coordinateComplementComplex_faces_antitone K U (Finset.Subset.refl A)) Finset.univ q h = h at hid
  rw [hid]


end

end LPCA


