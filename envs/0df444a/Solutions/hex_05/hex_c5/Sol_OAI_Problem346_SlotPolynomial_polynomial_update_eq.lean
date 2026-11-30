-- Prove2me | solution 1 for OAI.Problem346.SlotPolynomial.polynomial_update_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T17:50:01.546469+00:00
-- url     : https://prove2.me/submissions/31a8041e-4d6c-4927-8a6e-87a7f78dad13

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/SlotDerivative.lean:L109-L126
-- (upload_full_project.md Phase 4): solution for node OAI.Problem346.SlotPolynomial.polynomial_update_eq. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_54.hex_e1.Def_FoulkesHowe
import Definitions.hex_b5.hex_6f.Def_OAI_RepresentationTheory_FoulkesHowe_Model
import Definitions.hex_a4.hex_38.Def_OAI_RepresentationTheory_FoulkesHowe_DegreeOne
import Definitions.hex_ee.hex_a2.Def_OAI_RepresentationTheory_FoulkesHowe_Functoriality
import Definitions.hex_01.hex_76.Def_OAI_RepresentationTheory_FoulkesHowe_LinearCase
import Definitions.hex_05.hex_48.Def_OAI_RepresentationTheory_FoulkesHowe_PermanentPairing
import Definitions.hex_d3.hex_9a.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricLift
import Definitions.hex_51.hex_30.Def_OAI_RepresentationTheory_FoulkesHowe_AlgebraEvaluation
import Definitions.hex_20.hex_be.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricDual
import Definitions.hex_42.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_TensorPresentation
import Definitions.hex_04.hex_d9.Def_OAI_RepresentationTheory_FoulkesHowe_FiniteDimension
import Definitions.hex_66.hex_4a.Def_OAI_RepresentationTheory_FoulkesHowe_MonomialMultilinear
import Definitions.hex_4c.hex_0e.Def_OAI_RepresentationTheory_FoulkesHowe_Spanning
import Definitions.hex_f9.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Actions
import Definitions.hex_e5.hex_3e.Def_OAI_RepresentationTheory_FoulkesHowe_Naturality
import Definitions.hex_9a.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_DualEmbedding
import Definitions.hex_21.hex_9c.Def_OAI_RepresentationTheory_FoulkesHowe_PairingConstruction
import Definitions.hex_53.hex_67.Def_OAI_RepresentationTheory_FoulkesHowe_FoulkesMultilinear
import Definitions.hex_a7.hex_a8.Def_OAI_RepresentationTheory_FoulkesHowe_CanonicalMap
import Definitions.hex_21.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Multiplication
import Definitions.hex_b0.hex_26.Def_OAI_RepresentationTheory_FoulkesHowe_VanishingInduction
import Definitions.hex_b5.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_DiagonalCoefficient
import Definitions.hex_cc.hex_74.Def_OAI_RepresentationTheory_FoulkesHowe_FirstLabels
import Definitions.hex_a4.hex_82.Def_OAI_RepresentationTheory_FoulkesHowe_FlattenedForm
import Definitions.hex_e2.hex_d4.Def_OAI_RepresentationTheory_FoulkesHowe_MultilinearPolynomial
import Definitions.hex_d0.hex_5a.Def_OAI_RepresentationTheory_FoulkesHowe_BlockWeight
import Definitions.hex_c9.hex_f1.Def_OAI_RepresentationTheory_FoulkesHowe_FirstPolynomial
import Definitions.hex_cd.hex_c5.Def_OAI_RepresentationTheory_FoulkesHowe_PolynomialShift
import Definitions.hex_35.hex_eb.Def_OAI_RepresentationTheory_FoulkesHowe_FirstCounts
import Definitions.hex_61.hex_2a.Def_OAI_RepresentationTheory_FoulkesHowe_SlotDerivative
import Theorems.hex_56.hex_2f.Thm_OAI_Problem346_SlotPolynomial_polynomial_reindex

-- ---- from OAI.RepresentationTheory.FoulkesHowe.SlotDerivative ----
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem346.SlotPolynomial

variable {R A S I B : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq S]

variable [Fintype S] [Fintype I]

/-- Symmetry of coefficients induces invariance under the same permutation of slot labels. -/
theorem polynomial_reindex_of_invariant (c : (S → I) → R) (l : S → B)
    (e : Equiv.Perm S) (hc : ∀ k, c (k ∘ e) = c k) :
    polynomial c (l ∘ e) = polynomial c l := by
  rw [polynomial_reindex]
  congr 1
  funext k
  exact hc k

/-- Swapping two equal-labelled slots shows that replacing either label gives the same polynomial. -/
theorem polynomial_update_eq (c : (S → I) → R) (l : S → B) (s t : S) (dst : B)
    (hl : l s = l t)
    (hc : ∀ k, c (k ∘ Equiv.swap s t) = c k) :
    polynomial c (Function.update l s dst) = polynomial c (Function.update l t dst) := by
  classical
  have hlabels : Function.update l s dst =
      Function.update l t dst ∘ Equiv.swap s t := by
    funext j
    by_cases hjs : j = s
    · subst j
      simp
    by_cases hjt : j = t
    · subst j
      simp [hjs, Ne.symm hjs, hl]
    · simp [Equiv.swap_apply_of_ne_of_ne hjs hjt, hjs, hjt]
  rw [hlabels]
  exact polynomial_reindex_of_invariant c _ _ hc

end Problem346.SlotPolynomial

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem346 OAI.Problem346.SlotPolynomial
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.Problem346.SlotPolynomial.polynomial_update_eq := @_root_.OAI.Problem346.SlotPolynomial.polynomial_update_eq
