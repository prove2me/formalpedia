-- Prove2me | Definitions.hex_c0.hex_16.Def_LPCA_CoordinatePrimeStructure_Uninverted_Defs
-- name    : LPCA_CoordinatePrimeStructure_Uninverted_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-13T15:56:08.514113+00:00
-- url     : https://prove2.me/theorems/c0163a0f-cbf9-5a17-998e-1b0b53eca7fb
-- title:
--   Theorem 6.2 — structure isomorphism and uninverted-variable Čech maps
-- statement:
--   # Coordinate-prime structure theorem: the structure isomorphism and the uninverted variables
--
--   Let $\Delta$ be a simplicial complex on a finite vertex set $V$, let $\Bbbk$ be a field, $S=\Bbbk[x_v:v\in V]$, and fix $U\subseteq V$ with complement $T=V\setminus U$. Write $\mathfrak p_U=(x_t:t\in T)$, $S_T=\Bbbk[x_t:t\in T]$, $\mathfrak m_T=(x_t : t\in T)\subseteq S_T$, $\Gamma_A(\Delta)=\{\tau\subseteq T: A\cup\tau\in\Delta\}$ for $A\subseteq U$, and let $M_A$ be the span of the monomials in the $U$-variables with positive support exactly $A$. The local cohomology $H^q_{\mathfrak p_U}(\Bbbk[\Delta])$ is computed by the Čech complex $\check C^\bullet_T(\Bbbk[\Delta])$ that inverts only the variables $x_t$, $t\in T$. Multidegrees in $\mathbb Z^V$ are written $(c;b)$ with $c\in\mathbb Z^U$ and $b\in\mathbb Z^T$.
--
--   This file constructs the $\Bbbk$-linear isomorphism of Theorem 6.2,
--   $$\Phi:\ H^q_{\mathfrak p_U}(\Bbbk[\Delta])\ \xrightarrow{\ \cong\ }\ \bigoplus_{A\subseteq U} H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_A(\Delta)]\bigr)\otimes_\Bbbk M_A,$$
--   and proves the chain-level facts about multiplication by uninverted variables that are needed for its $S$-module structure.
--
--   1. **Uninverted variables at chain level.** Let $u\in U$ and let $a\in\mathbb Z^V$ have nonnegative $U$-coordinates, with $U$-positive support $A$; put $a'=a+e_u$ and $D=A\cup\{u\}$. Under the fixed-support identifications of Theorem 6.1, the degree-$a$ part of the Čech complex on the $T$-variables is the Čech complex of the link chart of $A$, and multiplication by $x_u$, from degree $a$ to degree $a'$, becomes the restriction map from the chart of $A$ to the chart of $D$ (the $T$-degree is unchanged). Read on the complement charts, for $c\in\mathbb N^U$, $c'=c+e_u$, this says that
--   $$x_u:\ \check C^\bullet_T(\Bbbk[\Delta])_{(c;b)}\longrightarrow \check C^\bullet_T(\Bbbk[\Delta])_{(c';b)}$$
--   corresponds to the Čech map $\check C^\bullet_{\mathfrak m_T}(\Bbbk[\Gamma_{A}(\Delta)])_b\to \check C^\bullet_{\mathfrak m_T}(\Bbbk[\Gamma_{\operatorname{supp}_+(c')}(\Delta)])_b$ induced by the inclusion $\Gamma_{\operatorname{supp}_+(c')}(\Delta)\subseteq\Gamma_A(\Delta)$; when $u\in A$ this map is the identity.
--   2. **Cohomology of a fixed exponent.** Taking cohomology gives, for $c\in\mathbb N^U$ and $b\in\mathbb Z^T$, an isomorphism
--   $$H^q\bigl(\check C^\bullet_T(\Bbbk[\Delta])_{(c;b)}\bigr)\cong H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_{\operatorname{supp}_+(c)}(\Delta)]\bigr)_b ,$$
--   compatible with multiplication by the inverted variables $x_t$, $t\in T$, and transforming multiplication by $x_u$, $u\in U$, into the map induced by $\Gamma_{\operatorname{supp}_+(c+e_u)}(\Delta)\subseteq \Gamma_{\operatorname{supp}_+(c)}(\Delta)$. If some $U$-coordinate of a multidegree is negative, the corresponding Čech cohomology vanishes.
--   3. **The structure isomorphism.** Summing the isomorphisms of (2) over $b$ for fixed $c$ identifies the $c$-fibre with $H^q_{\mathfrak m_T}(\Bbbk[\Gamma_{\operatorname{supp}_+(c)}(\Delta)])$; grouping the exponents $c$ by their positive support and using the monomial basis $\{x^c:\operatorname{supp}_+(c)=A\}$ of $M_A$ assembles these into $\Phi$. On the degree-$(c;b)$ piece $\Phi$ sends a class $\xi$ to $\bar\xi\otimes x^c$ in the $\operatorname{supp}_+(c)$-summand, where $\bar\xi$ is the image of $\xi$ under (2).
--   4. **Auxiliary facts.** In the tensor target, $s\cdot(h\otimes m)=(s h)\otimes m$ for $s\in S_T$, and constants act through the $\Bbbk$-structure. An additive property of elements of $H^q_{\mathfrak p_U}(\Bbbk[\Delta])$ that holds for $0$ and for every homogeneous class of degree $(c;b)$ with $c\in\mathbb N^U$ holds for all elements.
--
--   Here the local cohomology is the platform's Ext-colimit model, its $\mathbb Z^V$-grading is the one realised by the homogeneous Čech inclusions of the published support-cohomology pieces, and the vertex order used for Čech signs is given by a fixed embedding $V\hookrightarrow\mathbb N$.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Section 6, §6.1, Theorem 6.2 and its proof (taking cohomology in Theorem 6.1; the chain-level description of multiplication by x_u for u ∈ U: "multiplication retains a face τ ⊆ T precisely when A ∪ {u} ∪ τ ∈ Δ; otherwise it sends the corresponding monomial to zero", i.e. the Čech map induced by k[Γ_A(Δ)] → k[Γ_{A∪{u}}(Δ)]). Uses Lemma 2.1 (graded pieces of localizations of a Stanley–Reisner ring) through the published LPCA Theorem 6.1 fixed-support and fixed-exponent Čech complex isomorphisms (CoordinateFixedSupportComparison_SixOne, CoordinateFixedExponentCechComplex_SixOne, CoordinateGenericTensorAssembly_SixOne). Constructs the structure isomorphism coordinateStructureEquiv used in LPCA.coordinatePrimeStructureTheorem.

import Definitions.hex_5b.hex_33.Def_LPCA_CoordinatePrimeStructure_Target_Defs
import Definitions.hex_a0.hex_ae.Def_LPCA_Solutions_LPCA_CechComplex_SixTwo20261211_Defs
import Definitions.hex_e2.hex_9f.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixTwo20261211_Defs
import Definitions.hex_20.hex_75.Def_LPCA_Solutions_LPCA_CoordinateBooleanDiagram_SixTwo20261211_Defs
import Definitions.hex_7f.hex_25.Def_LPCA_Solutions_LPCA_CoordinateComplementComparison_SixOne20261024_Defs
import Definitions.hex_19.hex_f5.Def_LPCA_Solutions_LPCA_CoordinateComplementVariableAction_SixOne20261024_Defs
import Definitions.hex_d8.hex_b0.Def_LPCA_Solutions_LPCA_CoordinateExtendedComplementAction_SixOne20261024_Defs
import Definitions.hex_96.hex_1e.Def_LPCA_Solutions_LPCA_CoordinateFixedExponentCechComplex_SixOne20261024_Defs
import Definitions.hex_60.hex_02.Def_LPCA_Solutions_LPCA_CoordinateFixedExponentVariables_SixOne20261024_Defs
import Definitions.hex_3f.hex_86.Def_LPCA_Solutions_LPCA_CoordinateFixedSupportComparison_SixOne20261024_Defs
import Definitions.hex_53.hex_cf.Def_LPCA_Solutions_LPCA_CoordinateGenericTensorAssembly_SixOne20261024_Defs
import Definitions.hex_16.hex_a0.Def_LPCA_Solutions_LPCA_CoordinateSupportAssembly_SixOne20261024_Defs
import Definitions.hex_16.hex_e6.Def_LPCA_Solutions_LPCA_ComplementFaceNaturality_SixOne20261024_Defs
import Definitions.hex_92.hex_33.Def_LPCA_Solutions_LPCA_FaceRestrictionCoordinates_Defs
import Definitions.hex_d6.hex_30.Def_LPCA_Solutions_LPCA_GradedFaceRestrictionCech_Defs
import Definitions.hex_15.hex_e3.Def_LPCA_Solutions_LPCA_GradedSupportRestriction_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_a0.hex_d2.Def_LPCA_Solutions_LPCA_VertexCechRestriction_SixOne20261024_Defs
import Definitions.hex_c4.hex_03.Def_LPCA_Solutions_LPCA_VertexModuleScalars_SixTwo20261211_Defs
import Definitions.hex_c6.hex_ba.Def_LPCA_Solutions_LPCA_VertexPositiveShift_SixTwo20261211_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

universe u

section


open CategoryTheory


variable {V : Type u} [DecidableEq V] [Fintype V]

theorem eraseCoordinateDegree_increment_mem (U : Finset V) (a b : V → ℤ) (j : V)
    (hj : j ∈ U) (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    eraseCoordinateDegree U a = eraseCoordinateDegree U b := by
  funext v
  by_cases hv : v ∈ U
  · simp [eraseCoordinateDegree, hv]
  · have hne : v ≠ j := fun he => hv (he ▸ hj)
    simp [eraseCoordinateDegree, hv, hab v, hne]

theorem localizationCriterion_of_increment (K : Complex V) (F : Finset V) (a b : V → ℤ) (j : V)
    (hj : 0 ≤ a j) (hab : ∀ v, b v = a v + if v = j then 1 else 0)
    (hb : LocalizationCriterion K F b) : LocalizationCriterion K F a := by
  refine ⟨fun v hv => ?_, K.down_closed hb.2 ?_⟩
  · by_cases hvj : v = j
    · subst hvj; exact hj
    · have := hb.1 v hv
      rw [hab v, if_neg hvj] at this
      simpa using this
  · apply Finset.union_subset_union _ (Finset.Subset.refl F)
    intro v hv
    simp only [positiveSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hab v]
    split_ifs <;> omega

variable (k : Type u) [Field k]

attribute [local instance 2000] localizedTermAddCommGroup localizedTermModule

noncomputable local instance (priority := 3000) coordinateUninvertedTermAddCommMonoid
    (K : Complex V) (T : Finset V) (a : V → ℤ) (p : ℕ) :
    AddCommMonoid (LocalizedCechTerm k K T a p) :=
  (localizedTermAddCommGroup k K T a p).toAddCommMonoid

/-- Multiplication by an uninverted coordinate variable `x_u`, `u ∈ U`, read in the
fixed-support link charts: it becomes restriction from the link of `A` to the link of
`D = pos(a + e_u)`, with the same erased degree. -/
theorem coordinateFixedSupport_uninvertedVariable (rank : V ↪ ℕ) (K : Complex V)
    (U A D T : Finset V) (a b : V → ℤ) (j : V) (p : ℕ)
    (hj : j ∈ U) (hTU : Disjoint T U)
    (ha : ∀ v ∈ U, 0 ≤ a v) (hb : ∀ v ∈ U, 0 ≤ b v)
    (hA : coordinatePositivePart U a = A) (hD : coordinatePositivePart U b = D)
    (hAD : A ⊆ D)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0)
    (y : LocalizedCechTerm k K T a p) :
    coordinateFixedSupportActualTermEquiv k K U D T b p hTU hb hD
        (actualTermVariableMap k K T a b j p hab y) =
      (eqToIso (congrArg (fun d => ModuleCat.of k (LocalizedCechTerm k (coordinateLink K U D) T d p))
        (eraseCoordinateDegree_increment_mem U a b j hj hab))).hom
        (localizedCechTermRestriction k rank (coordinateLink_faces_antitone K U hAD) T
          (eraseCoordinateDegree U a) p
          (coordinateFixedSupportActualTermEquiv k K U A T a p hTU ha hA y)) := by
  classical
  have he := eraseCoordinateDegree_increment_mem U a b j hj hab
  apply (actualTermEquivModel k (coordinateLink K U D) T (eraseCoordinateDegree U b) p).injective
  change actualToModel k (coordinateLink K U D) T (eraseCoordinateDegree U b) p _ =
    actualToModel k (coordinateLink K U D) T (eraseCoordinateDegree U b) p _
  rw [coordinateFixedSupportActualTermEquiv_coordinates]
  funext G
  have hGa : LocalizationCriterion (coordinateLink K U D) G.1 (eraseCoordinateDegree U a) := by
    rw [he]; exact G.2.2.2
  rw [actualToModel_degree_cast_apply k (coordinateLink K U D) T _ _ p he _ G hGa]
  change actualToModel k K T b p (actualTermVariableMap k K T a b j p hab y)
    ((coordinateFixedSupportBasisEquiv K U D T b p hTU hb hD).symm G) = _
  rw [actualTermVariableMap_coordinates]
  have hcb : LocalizationCriterion K G.1 b := by
    have ht := criterion_coordinate_degree K U T G.1 b hTU G.2.1 hb
    rw [hD] at ht
    exact ht.mpr G.2.2.2
  have hca : LocalizationCriterion K G.1 a :=
    localizationCriterion_of_increment K G.1 a b j (ha j hj) hab hcb
  change (if hc : LocalizationCriterion K G.1 a then
    (pieceCoordinateEquiv k K G.1 a hc).symm (y ⟨G.1, G.2.1, G.2.2.1⟩) else 0) = _
  rw [dif_pos hca]
  have hr := congrFun (actualTermEquivModel_restriction k rank (coordinateLink_faces_antitone K U hAD) T
    (eraseCoordinateDegree U a) p
    (coordinateFixedSupportActualTermEquiv k K U A T a p hTU ha hA y)) ⟨G.1, G.2.1, G.2.2.1, hGa⟩
  change _ = actualToModel k (coordinateLink K U D) T (eraseCoordinateDegree U a) p _
    ⟨G.1, G.2.1, G.2.2.1, hGa⟩
  refine Eq.trans ?_ hr.symm
  change _ = actualToModel k (coordinateLink K U A) T (eraseCoordinateDegree U a) p
    (coordinateFixedSupportActualTermEquiv k K U A T a p hTU ha hA y) _
  rw [coordinateFixedSupportActualTermEquiv_coordinates]
  rfl

theorem coordinateFixedSupportCechComplexIso_uninverted (rank : V ↪ ℕ) (K : Complex V)
    (U A D T : Finset V) (a b : V → ℤ) (j : V)
    (hj : j ∈ U) (hTU : Disjoint T U)
    (ha : ∀ v ∈ U, 0 ≤ a v) (hb : ∀ v ∈ U, 0 ≤ b v)
    (hA : coordinatePositivePart U a = A) (hD : coordinatePositivePart U b = D)
    (hAD : A ⊆ D)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    localizedCechVariableMap k rank K T a b j hab ≫
        (coordinateFixedSupportCechComplexIso k rank K U D T b hTU hb hD).hom =
      (coordinateFixedSupportCechComplexIso k rank K U A T a hTU ha hA).hom ≫
        localizedCechRestriction k rank (coordinateLink_faces_antitone K U hAD) T
          (eraseCoordinateDegree U a) ≫
        (eqToIso (congrArg (fun d => localizedCechComplex k rank (coordinateLink K U D) T d)
          (eraseCoordinateDegree_increment_mem U a b j hj hab))).hom := by
  apply HomologicalComplex.hom_ext
  intro p
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    localizedCechComplex_degree_cast_f k rank (coordinateLink K U D) T _ _
      (eraseCoordinateDegree_increment_mem U a b j hj hab) p]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  exact coordinateFixedSupport_uninvertedVariable k rank K U A D T a b j p hj hTU ha hb hA hD hAD hab y

@[reassoc] theorem restrictionCechComplexIso_degree_cast {W : Type u} [DecidableEq W] [Fintype W]
    (rank : V ↪ ℕ) (K : Complex V) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e)
    (T : Finset W) {a b : V → ℤ} (hab : a = b)
    (ha : ∀ v, v ∉ Set.range e → a v = 0) (hb : ∀ v, v ∉ Set.range e → b v = 0) :
    (eqToIso (congrArg (fun d => localizedCechComplex k rank K (T.map e) d) hab)).hom ≫
        (restrictionCechComplexIso k rank K e hK T b hb).hom =
      (restrictionCechComplexIso k rank K e hK T a ha).hom ≫
        (eqToIso (congrArg (fun d => localizedCechComplex k (e.trans rank) (restrictComplex K e) T d)
          (congrArg (fun d => d ∘ e) hab))).hom := by
  subst b
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

theorem coordinateComplement_increment_mem (U : Finset V) (a b : V → ℤ) (j : V)
    (hj : j ∈ U) (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    a ∘ coordinateComplementEmbedding U = b ∘ coordinateComplementEmbedding U := by
  funext v
  have hne : v.1 ≠ j := fun he => v.2 (he ▸ hj)
  simp [coordinateComplementEmbedding, hab v.1, hne]

theorem coordinateFixedSupportComplementCechComplexIso_uninverted (rank : V ↪ ℕ) (K : Complex V)
    (U A D : Finset V) (a b : V → ℤ) (j : V) (hj : j ∈ U)
    (ha : ∀ v ∈ U, 0 ≤ a v) (hb : ∀ v ∈ U, 0 ≤ b v)
    (hA : coordinatePositivePart U a = A) (hD : coordinatePositivePart U b = D)
    (hAD : A ⊆ D)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    localizedCechVariableMap k rank K (coordinateCechSupport U) a b j hab ≫
        (coordinateFixedSupportComplementCechComplexIso k rank K U D b hb hD).hom =
      (coordinateFixedSupportComplementCechComplexIso k rank K U A a ha hA).hom ≫
        localizedCechRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U hAD) Finset.univ
          (a ∘ coordinateComplementEmbedding U) ≫
        (eqToIso (congrArg (fun d => localizedCechComplex k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex K U D) Finset.univ d)
          (coordinateComplement_increment_mem U a b j hj hab))).hom := by
  have he := eraseCoordinateDegree_increment_mem U a b j hj hab
  have hs := coordinateFixedSupportCechComplexIso_uninverted k rank K U A D (coordinateCechSupport U)
    a b j hj (coordinateCechSupport_disjoint U) ha hb hA hD hAD hab
  simp only [coordinateFixedSupportComplementCechComplexIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hs]
  congr 1
  dsimp only [coordinateCechSupport]
  rw [restrictionCechComplexIso_degree_cast_assoc k rank (coordinateLink K U D)
    (coordinateComplementEmbedding U) (coordinateLink_faces_in_complement K U D) Finset.univ he
    (eraseCoordinateDegree_zero_outside_complement U a)
    (eraseCoordinateDegree_zero_outside_complement U b)]
  rw [restrictionCechComplexIso_restriction_assoc k rank
    (coordinateLink_faces_antitone K U hAD) (coordinateComplementEmbedding U)
    (coordinateLink_faces_in_complement K U D) (coordinateLink_faces_in_complement K U A)
    Finset.univ (eraseCoordinateDegree U a) (eraseCoordinateDegree_zero_outside_complement U a)]
  congr 1
  rw [← localizedCechRestriction_degree_cast_assoc k ((coordinateComplementEmbedding U).trans rank)
    (coordinateComplementComplex_faces_antitone K U hAD) Finset.univ
    (eraseCoordinateDegree_complement U a)]
  simp only [eqToIso.hom, eqToHom_trans]


end

section


open CategoryTheory TensorProduct


variable {V : Type u} [DecidableEq V] [Fintype V]

theorem extendCoordinateDegree_increment_vertex (U : Finset V)
    (c c' : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ) (j : {v : V // v ∈ U})
    (hcc : ∀ v, c' v = c v + if v = j then 1 else 0) :
    ∀ v, extendCoordinateDegree U (fun v => (c' v : ℤ)) b v =
      extendCoordinateDegree U (fun v => (c v : ℤ)) b v + if v = j.1 then 1 else 0 := by
  intro v
  by_cases hv : v ∈ U
  · have hvj : (⟨v, hv⟩ : {v : V // v ∈ U}) = j ↔ v = j.1 :=
      ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
    simp only [extendCoordinateDegree, dif_pos hv, hcc ⟨v, hv⟩]
    by_cases h : v = j.1
    · rw [if_pos (hvj.mpr h), if_pos h]; push_cast; ring
    · rw [if_neg (fun h' => h (hvj.mp h')), if_neg h]; simp
  · have hne : v ≠ j.1 := fun he => hv (he ▸ j.2)
    simp [extendCoordinateDegree, hv, hne]

variable (k : Type u) [Field k]

theorem coordinateFixedExponentCechComplexIso_uninverted (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (c c' : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ)
    (j : {v : V // v ∈ U}) (hcc : ∀ v, c' v = c v + if v = j then 1 else 0) :
    localizedCechVariableMap k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b)
        (extendCoordinateDegree U (fun v => (c' v : ℤ)) b) j.1
        (extendCoordinateDegree_increment_vertex U c c' b j hcc) ≫
        (coordinateFixedExponentCechComplexIso k rank K U c' b).hom =
      (coordinateFixedExponentCechComplexIso k rank K U c b).hom ≫
        localizedCechRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U
            (coordinateExponentSupport_increment_subset U c c' j hcc)) Finset.univ b := by
  have hs := coordinateFixedSupportComplementCechComplexIso_uninverted k rank K U
    (coordinateExponentSupport U c) (coordinateExponentSupport U c')
    (extendCoordinateDegree U (fun v => (c v : ℤ)) b)
    (extendCoordinateDegree U (fun v => (c' v : ℤ)) b) j.1 j.2
    (extendCoordinateDegree_nonnegative U c b) (extendCoordinateDegree_nonnegative U c' b)
    (coordinatePositivePart_extend U c b) (coordinatePositivePart_extend U c' b)
    (coordinateExponentSupport_increment_subset U c c' j hcc)
    (extendCoordinateDegree_increment_vertex U c c' b j hcc)
  rw [coordinateFixedExponentCechComplexIso, coordinateFixedExponentCechComplexIso,
    Iso.trans_hom, Iso.trans_hom, reassoc_of% hs]
  have h1 := localizedCechRestriction_degree_cast k ((coordinateComplementEmbedding U).trans rank)
    (coordinateComplementComplex_faces_antitone K U
      (coordinateExponentSupport_increment_subset U c c' j hcc)) Finset.univ
    (extendCoordinateDegree_complement U (fun v => (c v : ℤ)) b)
  rw [Category.assoc]
  refine Eq.trans ?_ (congrArg (fun f => _ ≫ f) h1)
  simp only [eqToIso.hom, eqToHom_trans]

/-- The cohomology isomorphism `Ȟ(K, T, (c;b)) ≅ Ȟ(Γ_{supp c}, univ, b)` of the
fixed-exponent chart. -/
noncomputable def coordinateStructureCohomologyIso (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ) :
    localizedCechCohomology k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q ≅
      localizedCechCohomology k ((coordinateComplementEmbedding U).trans rank)
        (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).mapIso
    (coordinateFixedExponentCechComplexIso k rank K U c b)

/-- Fibre of the assembly over a fixed exponent `c`: the sum over complement degrees,
identified with the full support cohomology of `Γ_{supp c}`. -/
noncomputable def coordinateStructureFiberEquiv (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c : {v : V // v ∈ U} → ℕ) :
    DirectSum ({v : V // v ∉ U} → ℤ) (fun b => localizedCechCohomology k rank K
        (coordinateCechSupport U) (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q) ≃ₗ[k]
      coordinateGammaSupportField k K U (coordinateExponentSupport U c) q :=
  (DirectSum.congrLinearEquiv (fun b =>
      (coordinateStructureCohomologyIso k rank K U q c b).toLinearEquiv)).trans
    (supportCohomologyDirectSumIso k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ q).toLinearEquiv.symm

theorem coordinateStructure_hzero (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ) :
    ∀ a : V → ℤ, ¬ (∀ v ∈ U, 0 ≤ a v) →
      Subsingleton (localizedCechCohomology k rank K (coordinateCechSupport U) a q) := by
  intro a ha
  push Not at ha
  obtain ⟨v, hv, hneg⟩ := ha
  exact ModuleCat.subsingleton_of_isZero
    (negativeDegreeCechCohomology_isZero k rank K v (coordinateCechSupport U) a q
      (fun h => (mem_coordinateCechSupport U v).mp h hv) hneg)

/-- The structure isomorphism of Theorem 6.2. -/
noncomputable def coordinateStructureEquiv (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ) :
    supportCohomologyField k K (coordinateCechSupport U) q ≃ₗ[k]
      coordinateTensorTargetModule k K U q :=
  coordinateGenericTensorAssembly k U
    (fun a => localizedCechCohomology k rank K (coordinateCechSupport U) a q)
    (coordinateStructure_hzero k rank K U q)
    (fun A => coordinateGammaSupportField k K U A q)
    (coordinateStructureFiberEquiv k rank K U q)
    (supportCohomologyField k K (coordinateCechSupport U) q)
    (supportCohomologyDirectSumIso k rank K (coordinateCechSupport U) q).toLinearEquiv.symm

theorem coordinateStructureEquiv_inclusion (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ)
    (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ)
    (x : localizedCechCohomology k rank K (coordinateCechSupport U)
      (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q) :
    coordinateStructureEquiv k rank K U q
        (supportCohomologyDegreeInclusion k rank K (coordinateCechSupport U)
          (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q x) =
      DirectSum.lof k (Set.Iic U)
        (fun A => coordinateGammaSupportField k K U A.1 q ⊗[k] coordinateMonomialSpace k U A.1)
        ⟨coordinateExponentSupport U c, coordinateExponentSupport_subset U c⟩
        (supportCohomologyDegreeInclusion k ((coordinateComplementEmbedding U).trans rank)
            (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q
            ((coordinateStructureCohomologyIso k rank K U q c b).hom x) ⊗ₜ[k]
          coordinateMonomialBasis k U (coordinateExponentSupport U c) ⟨c, rfl⟩) := by
  have h := coordinateGenericTensorAssembly_leg k U
    (fun a => localizedCechCohomology k rank K (coordinateCechSupport U) a q)
    (coordinateStructure_hzero k rank K U q)
    (fun A => coordinateGammaSupportField k K U A q)
    (coordinateStructureFiberEquiv k rank K U q)
    (supportCohomologyField k K (coordinateCechSupport U) q)
    (supportCohomologyDirectSumIso k rank K (coordinateCechSupport U) q).toLinearEquiv.symm c b x
  have hE : coordinateStructureFiberEquiv k rank K U q c
      (DirectSum.lof k ({v : V // v ∉ U} → ℤ) (fun b => localizedCechCohomology k rank K
        (coordinateCechSupport U) (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q) b x) =
      supportCohomologyDegreeInclusion k ((coordinateComplementEmbedding U).trans rank)
        (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q
        ((coordinateStructureCohomologyIso k rank K U q c b).hom x) := by
    unfold coordinateStructureFiberEquiv
    rw [LinearEquiv.trans_apply, directSumCongrEquiv_lof]
    rfl
  rw [hE] at h
  have hc : supportCohomologyDegreeInclusion k rank K (coordinateCechSupport U)
      (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q x =
      directSumChartLeg k (fun a => localizedCechCohomology k rank K (coordinateCechSupport U) a q)
        (supportCohomologyField k K (coordinateCechSupport U) q)
        (supportCohomologyDirectSumIso k rank K (coordinateCechSupport U) q).toLinearEquiv.symm
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b) x := rfl
  rw [hc]
  unfold coordinateStructureEquiv
  exact h


end

section


open CategoryTheory TensorProduct


variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem coordinateTensorTarget_smul_lof (K : Complex V) (U : Finset V) (q : ℕ) (A : Set.Iic U)
    (s : MvPolynomial {v : V // v ∉ U} k)
    (h : coordinateGammaSupportField k K U A.1 q) (m : coordinateMonomialSpace k U A.1) :
    (s • DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) A (h ⊗ₜ m) :
        coordinateTensorTargetModule k K U q) =
      DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) A ((s • h) ⊗ₜ m) := by
  change s • DirectSum.lof (MvPolynomial {v : V // v ∉ U} k) (Set.Iic U)
      (coordinateTensorSummand k K U q) A (h ⊗ₜ m) =
    DirectSum.lof (MvPolynomial {v : V // v ∉ U} k) (Set.Iic U)
      (coordinateTensorSummand k K U q) A ((s • h) ⊗ₜ m)
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul']

theorem coordinateTensorTarget_C_smul (K : Complex V) (U : Finset V) (q : ℕ) (a : k)
    (y : coordinateTensorTargetModule k K U q) :
    (MvPolynomial.C a : MvPolynomial {v : V // v ∉ U} k) • y = a • y := by
  change (MvPolynomial.C a : MvPolynomial {v : V // v ∉ U} k) • y =
    a • (show DirectSum (Set.Iic U) (coordinateTensorSummand k K U q) from y)
  induction y using DirectSum.induction_on with
  | zero => rw [smul_zero, smul_zero]
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | of A z =>
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero, smul_zero]
    | add x y hx hy => rw [map_add, smul_add, smul_add, hx, hy]
    | tmul h m =>
      rw [← DirectSum.lof_eq_of k]
      rw [coordinateTensorTarget_smul_lof]
      rw [← LinearMap.map_smul, TensorProduct.smul_tmul']
      rfl

/-- Induction over the multidegree decomposition: an additive property that holds on
every piece of degree `(c;b)` with `c ∈ ℕ^U` holds everywhere. -/
theorem coordinateStructure_induction (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ)
    {P : supportCohomologyField k K (coordinateCechSupport U) q → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hleg : ∀ (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ) x,
      P (supportCohomologyDegreeInclusion k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q x)) :
    ∀ x, P x := by
  intro x
  have hx : x = (supportCohomologyDirectSumIso k rank K (coordinateCechSupport U) q).inv
      ((supportCohomologyDirectSumIso k rank K (coordinateCechSupport U) q).hom x) := by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  rw [hx]
  generalize (supportCohomologyDirectSumIso k rank K (coordinateCechSupport U) q).hom x = z
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | of a w =>
    by_cases ha : ∀ v ∈ U, 0 ≤ a v
    · obtain ⟨c, b, rfl⟩ : ∃ (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ),
          extendCoordinateDegree U (fun v => (c v : ℤ)) b = a := by
        refine ⟨fun v => (a v.1).toNat, a ∘ coordinateComplementEmbedding U, ?_⟩
        funext v
        by_cases hv : v ∈ U
        · simp [extendCoordinateDegree, hv, Int.toNat_of_nonneg (ha v hv)]
        · simp [extendCoordinateDegree, hv, coordinateComplementEmbedding]
      exact hleg c b w
    · have := coordinateStructure_hzero k rank K U q a ha
      rw [Subsingleton.elim w 0, map_zero, map_zero]
      exact h0

theorem coordinateStructureCohomologyIso_variable (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c : {v : V // v ∈ U} → ℕ)
    (b b' : {v : V // v ∉ U} → ℤ) (j : {v : V // v ∉ U})
    (hab : ∀ v, b' v = b v + if v = j then 1 else 0) :
    localizedCechCohomologyVariableMap k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b') j.1 q
        (extendCoordinateDegree_increment U (fun v => (c v : ℤ)) b b' j hab) ≫
        (coordinateStructureCohomologyIso k rank K U q c b').hom =
      (coordinateStructureCohomologyIso k rank K U q c b).hom ≫
        localizedCechCohomologyVariableMap k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b b' j q hab := by
  unfold localizedCechCohomologyVariableMap coordinateStructureCohomologyIso
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp,
    coordinateFixedExponentCechComplexIso_variable]

theorem coordinateStructureCohomologyIso_uninverted (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c c' : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ)
    (j : {v : V // v ∈ U}) (hcc : ∀ v, c' v = c v + if v = j then 1 else 0) :
    localizedCechCohomologyVariableMap k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b)
        (extendCoordinateDegree U (fun v => (c' v : ℤ)) b) j.1 q
        (extendCoordinateDegree_increment_vertex U c c' b j hcc) ≫
        (coordinateStructureCohomologyIso k rank K U q c' b).hom =
      (coordinateStructureCohomologyIso k rank K U q c b).hom ≫
        localizedCechCohomologyRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U
            (coordinateExponentSupport_increment_subset U c c' j hcc)) Finset.univ b q := by
  unfold localizedCechCohomologyVariableMap coordinateStructureCohomologyIso
    localizedCechCohomologyRestriction
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
    coordinateFixedExponentCechComplexIso_uninverted k rank K U c c' b j hcc, Functor.map_comp]
  rfl


end

end LPCA


