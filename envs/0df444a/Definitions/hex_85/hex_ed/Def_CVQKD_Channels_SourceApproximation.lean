-- Prove2me | Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
-- name    : CVQKD_Channels_SourceApproximation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:53.946323+00:00
-- url     : https://prove2.me/theorems/85ed685a-d30b-5ae5-948c-7795f1e64f10
-- title:
--   CVQKD Gaussian definitions for Channels / SourceApproximation
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.SourceApproximation` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Finite Alice-coordinate approximations of the actual full optical source. The approximation parameter is sent to infinity and imposes no attack cutoff. Specifically, it provides `cutoffSet`, `cutoffSet_tendsto`, `cutoffSquares_tendsto`, `eveBraKet`, `eveCutoffInclude_insert`, `evePhotonCutoff_eq_sum`, `evePhotonCutoff_tendsto`, `mem_cutoffSet`, `occupationBraKet`, `summable_sourceCoeff_norm` (10 declarations in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.SourceApproximation` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/SourceApproximation.lean#L18-L116

import Definitions.hex_be.hex_03.Def_CVQKD_Channels_Algebra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Finite Alice-coordinate approximations of the actual full optical source.
The approximation parameter is sent to infinity and imposes no attack cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace

/-- Absolute summability of the specified geometric source coefficients. -/
theorem summable_sourceCoeff_norm (n : ℕ) (p : Parameter) :
    Summable (fun d : Occupation (Fin n) => ‖sourceCoeff n p d‖) := by
  have hs := (hasSum_geometric_of_lt_one p.pos.le p.lt_one).mul_left
    (Real.sqrt (1 - p.val ^ 2))
  have he (d : Occupation (Fin n)) : ‖sourceCoeff n p d‖ =
      ∏ i, Real.sqrt (1 - p.val ^ 2) * p.val ^ d i := by
    simp only [sourceCoeff, norm_prod, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg p.pos.le]
  have hf : Summable (fun k : ℕ => ‖Real.sqrt (1 - p.val ^ 2) * p.val ^ k‖) := by
    simpa only [Real.norm_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg p.pos.le _))] using hs.summable
  simpa only [he] using (hasSum_occupation_prod
    (fun _ : Fin n => fun k => Real.sqrt (1 - p.val ^ 2) * p.val ^ k)
    (fun _ => Real.sqrt (1 - p.val ^ 2) * (1 - p.val)⁻¹)
    (fun _ => hf) (fun _ => hs)).summable

def cutoffSet (M : Type*) [Fintype M] [DecidableEq M] (L : ℕ) : Finset (Occupation M) :=
  (Finset.univ : Finset (CutoffIndex M L)).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_cutoffSet (M : Type*) [Fintype M] [DecidableEq M]
    (L : ℕ) (d : Occupation M) : d ∈ cutoffSet M L ↔ d.degree ≤ L := by
  simp only [cutoffSet, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hd
    exact ⟨⟨d, hd⟩, rfl⟩

theorem cutoffSet_tendsto (M : Type*) [Fintype M] [DecidableEq M] :
    Tendsto (cutoffSet M) atTop atTop := by
  apply Monotone.tendsto_atTop_atTop
  · intro K L hKL d hd
    exact (mem_cutoffSet M L d).mpr ((mem_cutoffSet M K d).mp hd |>.trans hKL)
  · intro s
    refine ⟨s.sup (fun d => d.degree), ?_⟩
    intro d hd
    exact (mem_cutoffSet M _ d).mpr (Finset.le_sup (f := fun d => d.degree) hd)

theorem cutoffSquares_tendsto (M : Type*) [Fintype M] [DecidableEq M] :
    Tendsto (fun L => cutoffSet M L ×ˢ cutoffSet M L) atTop atTop := by
  have hd : Tendsto (fun s : Finset (Occupation M) => (s, s)) atTop atTop :=
    tendsto_atTop_diagonal
  have hp : Tendsto (fun s : Finset (Occupation M) × Finset (Occupation M) => s.1 ×ˢ s.2)
      atTop atTop := tendsto_finsetProd_atTop
  simpa only [Function.comp_def] using hp.comp (hd.comp (cutoffSet_tendsto M))

variable {M G : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem eveCutoffInclude_insert (L : ℕ) (a : CutoffIndex M L) :
    (eveCutoffInclude (M := M) (E := G) L).toContinuousLinearMap ∘L (insert (F := G) a) =
      eveKet (E := G) (occupationKet a.val) := by
  apply ContinuousLinearMap.ext
  intro e
  apply lp.ext
  funext d
  change eveCutoffInclude (M := M) (E := G) L (insert a e) d =
    eveProduct (occupationKet a.val) e d
  rw [eveCutoffInclude_apply, eveProduct_apply, occupationKet_apply]
  by_cases hd : d = a.val
  · subst d
    rw [dif_pos a.property]
    simp [insert_apply]
  · by_cases hL : d.degree ≤ L
    · rw [dif_pos hL]
      have ha : (⟨d, hL⟩ : CutoffIndex M L) ≠ a := fun h => hd (congrArg Subtype.val h)
      simp only [insert_apply, if_neg ha, if_neg hd, zero_smul]
    · simp only [dif_neg hL, if_neg hd, zero_smul]

theorem evePhotonCutoff_eq_sum (L : ℕ) (v : EveSpace (Occupation M) G) :
    evePhotonCutoff L v = ∑ d ∈ cutoffSet M L,
      lp.single (E := fun _ : Occupation M => G) 2 d (v d) := by
  change eveCutoffInclude L (eveCutoffCoordinates L v) = _
  simp only [cutoffSet, Finset.sum_map, Function.Embedding.coeFn_mk]
  change (∑ a : CutoffIndex M L, lp.single (E := fun _ : Occupation M => G)
    2 a.val (eveCutoffCoordinates L v a)) = _
  simp only [eveCutoffCoordinates_apply]

theorem evePhotonCutoff_tendsto (v : EveSpace (Occupation M) G) :
    Tendsto (fun L => evePhotonCutoff L v) atTop (nhds v) := by
  simpa only [evePhotonCutoff_eq_sum, SummationFilter.unconditional, Function.comp_def] using
    (lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) v).comp (cutoffSet_tendsto M)

omit [Fintype M] in
theorem occupationBraKet (i j : Occupation M) :
    (eveBra (E := G) (occupationKet i)) ∘L eveKet (occupationKet j) =
      if i = j then 1 else 0 := by
  classical
  ext e
  simp only [comp_apply, eveKet_apply, eveBra_product, occupationKet_inner]
  split_ifs <;> simp

omit [Fintype M] [DecidableEq M] in
theorem eveBraKet (x y : Space M) :
    (eveBra (E := G) x) ∘L eveKet y = inner ℂ x y • (1 : G →L[ℂ] G) := by
  ext e
  simp only [comp_apply, eveKet_apply, eveBra_product, smul_apply, one_apply_eq_self]

end CVQKD.Channels


