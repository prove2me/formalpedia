-- Prove2me | Definitions.hex_77.hex_5d.Def_CVQKD_Parallel_ClippingAssembly_ClippingAlgebra
-- name    : CVQKD_Parallel_ClippingAssembly_ClippingAlgebra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:12.778394+00:00
-- url     : https://prove2.me/theorems/775dc3ac-5c22-53e8-af32-1f5455442307
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / ClippingAlgebra
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.ClippingAlgebra` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Elementary algebra for the literal continuous-clipping expressions. These lemmas introduce no canonical filter definitions and contain no spectral expansions or thermal-loss calculations. Specifically, it provides `clipping_F_contraction`, `clipping_G_caps`, `clipping_G_contraction`, `clipping_conditional_scalar`, `clipping_f_continuous`, `clipping_g_continuous`, `normalized_operator_mem_Icc`, `positiveContraction_spectrum`, `sandwich_cfc_operator` (9 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.ClippingAlgebra` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/ClippingAlgebra.lean#L14-L174

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_66.hex_06.Def_CVQKD_Parallel_ClippingAssembly_ActualDensity
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Elementary algebra for the literal continuous-clipping expressions.
These lemmas introduce no canonical filter definitions and contain no
spectral expansions or thermal-loss calculations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fixed-threshold scalar continuity; no spectral premise. -/
theorem clipping_f_continuous (α : ℝ) :
    Continuous (fun x : ℝ => Real.sqrt (min 1 (x / α))) := by fun_prop

theorem clipping_g_continuous {β : ℝ} (hβ : 0 < β) :
    Continuous (fun x : ℝ => Real.sqrt (β / max β x)) := by
  apply Continuous.sqrt
  exact continuous_const.div (continuous_const.max continuous_id)
    (fun x => ne_of_gt (lt_of_lt_of_le hβ (le_max_left β x)))

theorem clipping_conditional_scalar {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    Real.sqrt (β / max β x) * x * Real.sqrt (β / max β x) = min x β := by
  have hm : 0 < max β x := lt_of_lt_of_le hβ (le_max_left _ _)
  have hs := Real.sq_sqrt (div_nonneg hβ.le hm.le)
  by_cases hxb : x ≤ β
  · rw [max_eq_left hxb, div_self hβ.ne', Real.sqrt_one, min_eq_left hxb]
    ring
  · have hbx := le_of_not_ge hxb
    rw [max_eq_right hbx, min_eq_right hbx] at *
    have hxpos : 0 < x := lt_of_lt_of_le hβ hbx
    have he : (β / x) * x = β := div_mul_cancel₀ _ hxpos.ne'
    nlinarith

/-- The actual normalized-state operator lies in the fixed spectral band. -/
theorem normalized_operator_mem_Icc {T : HermitianTC H}
    (hp : Positive T) (ht : realTrace T = 1) :
    operator T ∈ Set.Icc (0 : H →L[ℂ] H) 1 := by
  have h0 := (nonneg_iff_isPositive _).mpr hp
  exact ⟨h0, (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mp (ht ▸ hp.operator_norm_le)⟩

theorem positiveContraction_spectrum {T : H →L[ℂ] H}
    (h0 : 0 ≤ T) (h1 : T ≤ 1) : spectrum ℝ T ⊆ Set.Icc 0 1 := by
  intro x hx
  exact ⟨spectrum_nonneg_of_nonneg h0 hx,
    (CFC.le_one_iff (R := ℝ) T (IsSelfAdjoint.of_nonneg h0)).mp h1 x hx⟩

/-- Literal F is a bounded positive contraction; it is not assigned a
trace-class type. -/
theorem clipping_F_contraction (α : ℝ) (T : H →L[ℂ] H) :
    0 ≤ cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) T ∧
      cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) T ≤ 1 := by
  constructor
  · exact cfc_nonneg (fun _ _ => Real.sqrt_nonneg _)
  · exact cfc_le_one _ T (fun x _ => Real.sqrt_le_one.mpr (min_le_left _ _))

/-- Literal G is a bounded positive contraction, for every beta>0. -/
theorem clipping_G_contraction {β : ℝ} (hβ : 0 < β) (T : H →L[ℂ] H) :
    0 ≤ cfc (fun x : ℝ => Real.sqrt (β / max β x)) T ∧
      cfc (fun x : ℝ => Real.sqrt (β / max β x)) T ≤ 1 := by
  constructor
  · exact cfc_nonneg (fun _ _ => Real.sqrt_nonneg _)
  · apply cfc_le_one
    intro x _
    apply Real.sqrt_le_one.mpr
    exact (div_le_one (lt_of_lt_of_le hβ (le_max_left _ _))).mpr (le_max_left _ _)

/-- Hermitian CFC sandwiches are a single scalar-functional-calculus
expression. This is algebra, not a spectral-to-loss expansion. -/
theorem sandwich_cfc_operator {T : HermitianTC H} (hp : Positive T)
    (f : ℝ → ℝ) (hf : Continuous f) :
    operator (sandwichMap (cfc f (operator T)) T) =
      cfc (fun x : ℝ => f x * x * f x) (operator T) := by
  have hs : IsSelfAdjoint (operator T) := IsSelfAdjoint.of_nonneg ((nonneg_iff_isPositive _).mpr hp)
  have hc : (cfc f (operator T)).adjoint = cfc f (operator T) := cfc_predicate f (operator T)
  change cfc f (operator T) * operator T * (cfc f (operator T)).adjoint = _
  rw [hc]
  rw [cfc_mul (fun x => f x * x) f (operator T) (hf.mul continuous_id).continuousOn hf.continuousOn,
    cfc_mul f (fun x : ℝ => x) (operator T) hf.continuousOn continuous_id.continuousOn,
    cfc_id' ℝ (operator T) hs]

/-- Both conditional order caps, for the literal CFC filter on the
conditional state. No comparison with the unconditional state is asserted. -/
theorem clipping_G_caps {β : ℝ} (hβ : 0 < β) {T : HermitianTC H} (hp : Positive T) :
    let G := cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator T)
    operator (sandwichMap G T) ≤ operator T ∧
      operator (sandwichMap G T) ≤ β • (1 : H →L[ℂ] H) := by
  have hs : IsSelfAdjoint (operator T) := IsSelfAdjoint.of_nonneg ((nonneg_iff_isPositive _).mpr hp)
  have he : operator (sandwichMap (cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator T)) T) =
      cfc (fun x : ℝ => min x β) (operator T) := by
    rw [sandwich_cfc_operator hp _ (clipping_g_continuous hβ)]
    exact cfc_congr fun x hx => clipping_conditional_scalar hβ
      (spectrum_nonneg_of_nonneg ((nonneg_iff_isPositive _).mpr hp) hx)
  dsimp only
  rw [he]
  constructor
  · nth_rw 2 [← cfc_id' ℝ (operator T) hs]
    exact cfc_mono (fun x _ => min_le_left x β)
  · have h := cfc_le_algebraMap (fun x : ℝ => min x β) β (operator T)
      (fun x _ => min_le_right x β) (by fun_prop) hs
    simpa only [Algebra.algebraMap_eq_smul_one] using h

end CVQKD.Parallel.ClippingAssembly


