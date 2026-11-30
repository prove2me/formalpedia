-- Prove2me | Definitions.hex_7a.hex_29.Def_OAI_RepresentationTheory_PartialPermutation_ClassCharacters
-- name    : OAI_RepresentationTheory_PartialPermutation_ClassCharacters
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T20:15:20.195335+00:00
-- url     : https://prove2.me/theorems/7a29c22b-d73f-41a3-b3b2-8e6db80729f7
-- title:
--   Class characters and the bound on irreducible representations by conjugacy classes
-- statement:
--   This file turns characters into functions on conjugacy classes and shows that a finite group has at most as many pairwise non-isomorphic irreducible complex representations as conjugacy classes.
--
--   **Setting.** Let $G$ be a group, $V$ a finite-dimensional complex vector space and $\rho:G\to GL(V)$ a representation, with character $\chi_\rho(g)=\operatorname{tr}\rho(g)$. Write $\mathrm{Cl}(G)$ for the set of conjugacy classes of $G$ and $[g]$ for the class of $g$.
--
--   1. **Class invariance.** If $g$ and $h$ are conjugate in $G$, then $\chi_\rho(g)=\chi_\rho(h)$.
--
--   2. **Class character.** The class function $\tilde\chi_\rho:\mathrm{Cl}(G)\to\mathbb{C}$ defined by $\tilde\chi_\rho([g])=\chi_\rho(g)$.
--
--   3. **Linear independence.** Assume now that $G$ is finite. Let $(\rho_i)_{i\in I}$ be a family, indexed by a finite set $I$, of irreducible representations of $G$ on finite-dimensional complex vector spaces $V_i$, such that $\rho_i$ and $\rho_j$ are isomorphic if and only if $i=j$. Then the class characters $\tilde\chi_{\rho_i}$, $i\in I$, are linearly independent in the vector space of functions $\mathrm{Cl}(G)\to\mathbb{C}$.
--
--   4. **Counting bound.** For every such family,
--   $$
--   |I|\;\le\;|\mathrm{Cl}(G)| .
--   $$
--
--   This is the upper half of the classical count of irreducible representations by conjugacy classes. For the symmetric group it is combined with the injection of conjugacy classes into Young diagrams and with the non-isomorphism of Specht modules of different shapes, to conclude that the Specht modules exhaust the irreducible representations.
--
--   **Formalization Note** Items 1 and 2 (`character_eq_of_isConj`, `classCharacter`) hold for an arbitrary group. Items 3 and 4 (`independent_classCharacters`, `irreducible_family_card_le_conjClasses`) assume `[Fintype G]` and `Representation.IsIrreducible` for each member of the family, and express pairwise non-isomorphism as `Nonempty (Representation.Equiv (ρ i) (ρ j)) ↔ i = j`; the number of conjugacy classes is `Nat.card (ConjClasses G)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/PartialPermutation/ClassCharacters.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/PartialPermutation/ClassCharacters.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the PartialPermutation mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_f9.hex_4b.Def_PartialPermutation
import Definitions.hex_cd.hex_e2.Def_OAI_RepresentationTheory_PartialPermutation_SchurAverage
import Definitions.hex_91.hex_3a.Def_OAI_RepresentationTheory_PartialPermutation_ModuleTransport
import Definitions.hex_be.hex_43.Def_OAI_RepresentationTheory_PartialPermutation_Components
import Definitions.hex_d8.hex_7d.Def_OAI_RepresentationTheory_PartialPermutation_CentralKernels
import Definitions.hex_23.hex_eb.Def_OAI_RepresentationTheory_PartialPermutation_CompleteKernels
import Definitions.hex_2b.hex_d6.Def_OAI_RepresentationTheory_PartialPermutation_RegularRepresentation
import Definitions.hex_2a.hex_30.Def_OAI_RepresentationTheory_PartialPermutation_Plancherel
import Definitions.hex_1d.hex_d3.Def_OAI_RepresentationTheory_PartialPermutation_TrivialRepresentation
import Definitions.hex_dd.hex_22.Def_OAI_RepresentationTheory_PartialPermutation_ConvolutionKernels
import Definitions.hex_57.hex_91.Def_OAI_RepresentationTheory_PartialPermutation_ComponentGeometry
import Definitions.hex_03.hex_05.Def_OAI_RepresentationTheory_PartialPermutation_SmallKernels
import Definitions.hex_30.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_ProjectionCovers
import Definitions.hex_e9.hex_32.Def_OAI_RepresentationTheory_PartialPermutation_Restriction
import Definitions.hex_53.hex_a3.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicMatrices
import Definitions.hex_ec.hex_93.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicKernels
import Definitions.hex_93.hex_db.Def_OAI_RepresentationTheory_PartialPermutation_Equivalences
import Definitions.hex_7a.hex_2f.Def_OAI_RepresentationTheory_PartialPermutation_SymmetricTransfer
import Definitions.hex_c9.hex_3b.Def_OAI_RepresentationTheory_PartialPermutation_StandardTableaux
import Definitions.hex_e7.hex_1f.Def_OAI_RepresentationTheory_PartialPermutation_RankFillings
import Definitions.hex_68.hex_1a.Def_OAI_RepresentationTheory_PartialPermutation_DiagonalBounds
import Definitions.hex_40.hex_49.Def_OAI_RepresentationTheory_PartialPermutation_FillingExtensions
import Definitions.hex_a0.hex_c4.Def_OAI_RepresentationTheory_PartialPermutation_Interleavings
import Definitions.hex_2b.hex_6a.Def_OAI_RepresentationTheory_PartialPermutation_RowBounds
import Definitions.hex_e1.hex_ed.Def_OAI_RepresentationTheory_PartialPermutation_Truncation
import Definitions.hex_ea.hex_b0.Def_OAI_RepresentationTheory_PartialPermutation_TailBounds
import Definitions.hex_6a.hex_ab.Def_OAI_RepresentationTheory_PartialPermutation_DiagramCounts
import Definitions.hex_de.hex_67.Def_OAI_RepresentationTheory_PartialPermutation_DeficitCounts
import Definitions.hex_73.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_TableauWeights
import Definitions.hex_79.hex_ab.Def_OAI_RepresentationTheory_PartialPermutation_Tabloids
import Definitions.hex_0c.hex_16.Def_OAI_RepresentationTheory_PartialPermutation_ColumnSorting
import Definitions.hex_7e.hex_62.Def_OAI_RepresentationTheory_PartialPermutation_AlternatingTabloids
import Definitions.hex_ff.hex_a9.Def_OAI_RepresentationTheory_PartialPermutation_Polytabloids
import Definitions.hex_db.hex_a0.Def_OAI_RepresentationTheory_PartialPermutation_SpechtModules
import Definitions.hex_b5.hex_c7.Def_OAI_RepresentationTheory_PartialPermutation_ColumnRearrangement
import Definitions.hex_6e.hex_71.Def_OAI_RepresentationTheory_PartialPermutation_TableauVectors
import Definitions.hex_06.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_CrossTableaux
import Definitions.hex_19.hex_2a.Def_OAI_RepresentationTheory_PartialPermutation_SpechtShapes
import Definitions.hex_53.hex_f9.Def_OAI_RepresentationTheory_PartialPermutation_ConjugacyCounts

namespace OAI

section
namespace PartialPermutation
noncomputable section
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
lemma character_eq_of_isConj {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {g h : G} (H : IsConj g h) :
    ρ.character g=ρ.character h := by
  obtain ⟨k,rfl⟩ := isConj_iff.mp H
  exact (ρ.char_conj _ _).symm

def classCharacter {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : ConjClasses G → ℂ :=
  Quotient.lift ρ.character (fun _ _ h => character_eq_of_isConj ρ h)

omit [Fintype G] in
lemma classCharacter_mk {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    classCharacter ρ (ConjClasses.mk g)=ρ.character g := rfl

lemma independent_classCharacters {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, Representation.IsIrreducible (ρ i)]
    (hd : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) ↔ i=j) :
    LinearIndependent ℂ (fun i => classCharacter (ρ i)) := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := G)).ne')
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have he (g : G) : (∑ i, a i*(ρ i).character g)=0 := by
    have h := congrFun ha (ConjClasses.mk g)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,classCharacter_mk,Pi.zero_apply] using h
  calc
    a j = ∑ i, a i * ((Nat.card G : ℂ)⁻¹ * ∑ g, (ρ i).character g * (ρ j).character g⁻¹) := by
      simp only [Representation.char_orthonormal,hd]
      simp
    _ = (Nat.card G : ℂ)⁻¹ * ∑ g, (∑ i, a i*(ρ i).character g) * (ρ j).character g⁻¹ := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp [he]

lemma irreducible_family_card_le_conjClasses {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, Representation.IsIrreducible (ρ i)]
    (hd : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) ↔ i=j) :
    Fintype.card ι ≤ Nat.card (ConjClasses G) := by
  let : Fintype (ConjClasses G) := Fintype.ofFinite _
  simpa using (independent_classCharacters V ρ hd).fintype_card_le_finrank

end
end PartialPermutation

end

end OAI


