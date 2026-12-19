-- Prove2me | Definitions.hex_73.hex_32.Def_CVQKD_Channels_SourceState
-- name    : CVQKD_Channels_SourceState
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:03.300398+00:00
-- url     : https://prove2.me/theorems/73326bda-7662-5f8f-8fe0-b6bbb334b8da
-- title:
--   CVQKD Gaussian definitions for Channels / SourceState
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.SourceState` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The constructed infinite Alice/channel output is a positive, trace-one operator in the actual trace class. Full output basis sums include all Eve ranks. Specifically, it provides `output_occupation_positiveTrace`, `sourceEntry_bra`, `sourceOperator_bra`, `sourceOperator_diagonal`, `sourceOperator_positiveTrace`, `sourceState`, `sourceState_operator`, `sourceState_positive`, `sourceState_trace` (9 declarations in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.SourceState` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/SourceState.lean#L16-L120

import Definitions.hex_be.hex_03.Def_CVQKD_Channels_Algebra
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis

/-! The constructed infinite Alice/channel output is a positive, trace-one
operator in the actual trace class. Full output basis sums include all Eve ranks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem sourceEntry_bra (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G)
    (i j a b : Occupation (Fin n)) :
    ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet j))
      (sourceEntry n p N a b).val =
      if (a, b) = (i, j) then (sourceCoeff n p i * conj (sourceCoeff n p j)) •
        (N.map (rankOneTC (occupationKet i) (occupationKet j))).val else 0 := by
  change ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet j))
    ((sourceCoeff n p a * conj (sourceCoeff n p b)) •
      ambientCross (eveKet (occupationKet a)) (eveKet (occupationKet b))
        (N.map (rankOneTC (occupationKet a) (occupationKet b))).val) = _
  rw [map_smul, ambientCross_comp, occupationBraKet, occupationBraKet]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      simp [ambientCross_apply]
      rfl
    · simp [hb, Ne.symm hb, ambientCross_apply]
  · simp [ha, Ne.symm ha, ambientCross_apply]

theorem sourceOperator_bra (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i j : Occupation (Fin n)) :
    ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet j))
      (sourceOperator n p N) =
      (sourceCoeff n p i * conj (sourceCoeff n p j)) •
        (N.map (rankOneTC (occupationKet i) (occupationKet j))).val := by
  rw [sourceOperator, (ambientCross (eveBra (E := G) (occupationKet i))
    (eveBra (occupationKet j))).map_tsum (summable_sourceEntry_norm n p N).of_norm]
  simp only [sourceEntry_bra]
  exact tsum_ite_eq (i, j) _

theorem sourceOperator_diagonal (n : ℕ) [DecidableEq (Occupation (Fin n))] (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i : Occupation (Fin n)) (v : G) :
    (inner ℂ (lp.single 2 i v) (sourceOperator n p N (lp.single 2 i v))).re =
      ‖sourceCoeff n p i‖ ^ 2 *
        (inner ℂ v ((N.map (rankOneTC (occupationKet i) (occupationKet i))).val v)).re := by
  have he : lp.single (E := fun _ : Occupation (Fin n) => G) 2 i v =
      eveKet (E := G) (occupationKet i) v := by
    apply lp.ext
    funext a
    simp only [eveKet_apply, eveProduct_apply, occupationKet_apply,
      lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [he]
  calc
    _ = (inner ℂ v (ambientCross (eveBra (occupationKet i)) (eveBra (occupationKet i))
        (sourceOperator n p N) v)).re := by
      simp only [ambientCross_apply, eveBra, adjoint_adjoint, comp_apply, adjoint_inner_right]
    _ = _ := by
      rw [sourceOperator_bra]
      simp only [smul_apply, inner_smul_right, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]

theorem output_occupation_positiveTrace (n : ℕ)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i : Occupation (Fin n)) :
    positiveOperatorTrace (N.map (rankOneTC (occupationKet i) (occupationKet i))).val = 1 := by
  have hp := N.positive (rankOneTC (occupationKet i) (occupationKet i)) (isPositive_rankOne_self _)
  have hf := (positive_mem_iff hp).mp (N.map (rankOneTC (occupationKet i) (occupationKet i))).property
  have ht := congrArg Complex.re (trace_positive
    (N.map (rankOneTC (occupationKet i) (occupationKet i))) hp)
  simp only [N.trace_preserving, trace_rankOneTC, inner_self_eq_norm_sq_to_K,
    occupationKet_norm, Complex.ofReal_re] at ht
  rw [← ENNReal.ofReal_toReal hf, ← ht]
  norm_num

theorem sourceOperator_positiveTrace (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    positiveOperatorTrace (sourceOperator n p N) = 1 := by
  rw [positiveOperatorTrace_eq_basis (eveBasis (chosenBasis G)) (sourceOperator_positive n p N)]
  simp only [eveBasis_apply]
  rw [ENNReal.tsum_prod']
  simp_rw [sourceOperator_diagonal]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.tsum_mul_left]
  have hb (i : Occupation (Fin n)) :
      (∑' k, ENNReal.ofReal ((inner ℂ (chosenBasis G k)
        ((N.map (rankOneTC (occupationKet i) (occupationKet i))).val (chosenBasis G k))).re)) = 1 := by
    rw [← positiveOperatorTrace_eq_basis (chosenBasis G)
      (N.positive _ (isPositive_rankOne_self _))]
    exact output_occupation_positiveTrace n N i
  simp_rw [hb, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    (hasSum_sourceCoeff_norm_sq n p).summable, (hasSum_sourceCoeff_norm_sq n p).tsum_eq]
  norm_num

/-- The trace-class element is constructed only after its finite positive trace
has been proved. No completion of the trace-class subtype is presumed. -/
def sourceState (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) :
    HermitianTC (EveSpace (Occupation (Fin n)) G) :=
  ofPositive ⟨sourceOperator n p N,
    (positive_mem_iff (sourceOperator_positive n p N)).mpr
      (by rw [sourceOperator_positiveTrace]; exact ENNReal.one_ne_top)⟩
    (sourceOperator_positive n p N)

@[simp] theorem sourceState_operator (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : operator (sourceState n p N) = sourceOperator n p N := rfl

theorem sourceState_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : Positive (sourceState n p N) :=
  sourceOperator_positive n p N

@[simp] theorem sourceState_trace (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : realTrace (sourceState n p N) = 1 := by
  rw [positive_trace _ (sourceState_positive n p N), sourceState_operator, sourceOperator_positiveTrace]
  norm_num

end CVQKD.Channels


