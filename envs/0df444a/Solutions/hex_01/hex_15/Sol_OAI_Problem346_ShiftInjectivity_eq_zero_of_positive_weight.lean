-- Prove2me | solution 1 for OAI.Problem346.ShiftInjectivity.eq_zero_of_positive_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T17:33:52.468905+00:00
-- url     : https://prove2.me/submissions/1bc74f3d-a26f-44de-ba2c-0b88d7bfe93b

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/ShiftInjectivity.lean:L45-L66
-- (upload_full_project.md Phase 4): solution for node OAI.Problem346.ShiftInjectivity.eq_zero_of_positive_weight. The node keeps its source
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

-- ---- from OAI.RepresentationTheory.FoulkesHowe.ShiftInjectivity ----
namespace OAI

noncomputable section

namespace Problem346
namespace ShiftInjectivity

variable {K M : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M]

/-- A weight-raising operator increases the weight of its iterates by two. -/
theorem weight_pow (E H : Module.End K M)
    (hHE : ∀ z, H (E z) = E (H z) + (2 : K) • E z)
    (x : M) (w : K) (hx : H x = w • x) (n : ℕ) :
    H ((E ^ n) x) = (w + 2 * (n : K)) • (E ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, hHE, ih, map_smul,
      ← add_smul]
    congr 1
    push_cast
    ring

/-- The lowering operator on a string generated from a vector in its kernel. -/
theorem lowering_pow (D E H : Module.End K M)
    (hDE : ∀ z, D (E z) = E (D z) - H z)
    (hHE : ∀ z, H (E z) = E (H z) + (2 : K) • E z)
    (x : M) (w : K) (hx : H x = w • x) (hDx : D x = 0) (n : ℕ) :
    D ((E ^ (n + 1)) x) =
      (-((n + 1 : K) * (w + n))) • (E ^ n) x := by
  induction n with
  | zero =>
    simp [hDE, hDx, hx]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, hDE, ih,
      weight_pow E H hHE x w hx (n + 1), map_smul]
    rw [← Module.End.mul_apply, ← pow_succ', ← sub_smul]
    congr 1
    push_cast
    ring

/-- Positive-weight vectors killed by a lowering operator vanish provided that the
opposite operator acts nilpotently on that vector. This is the algebraic form of
positive-weight differential injectivity and requires no inner product. -/
theorem eq_zero_of_positive_weight (D E H : Module.End K M)
    (hDE : ∀ z, D (E z) = E (D z) - H z)
    (hHE : ∀ z, H (E z) = E (H z) + (2 : K) • E z)
    (x : M) (w : ℕ) (hw : 0 < w) (hx : H x = (w : K) • x)
    (hDx : D x = 0) (hnil : ∃ N : ℕ, (E ^ N) x = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := hnil
  induction N with
  | zero => simpa using hN
  | succ n ih =>
    apply ih
    have h := lowering_pow D E H hDE hHE x (w : K) hx hDx n
    rw [hN, map_zero] at h
    have hc : (-((n + 1 : K) * ((w : K) + n))) ≠ 0 := by
      apply neg_ne_zero.mpr
      apply mul_ne_zero
      · exact_mod_cast (Nat.succ_ne_zero n)
      · have : w + n ≠ 0 := by omega
        exact_mod_cast this
    exact (smul_eq_zero.mp h.symm).resolve_left hc

end ShiftInjectivity
end Problem346

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem346 OAI.Problem346.ShiftInjectivity


theorem solution : type_of% @_root_.OAI.Problem346.ShiftInjectivity.eq_zero_of_positive_weight := @_root_.OAI.Problem346.ShiftInjectivity.eq_zero_of_positive_weight
