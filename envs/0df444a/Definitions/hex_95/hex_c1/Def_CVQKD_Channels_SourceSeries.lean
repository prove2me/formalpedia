-- Prove2me | Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
-- name    : CVQKD_Channels_SourceSeries
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:25.137758+00:00
-- url     : https://prove2.me/theorems/95c136d6-10e2-544d-b356-ecf3762dd899
-- title:
--   CVQKD Gaussian definitions for Channels / SourceSeries
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.SourceSeries` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The actual mixed retained-Alice source is first constructed in complete bounded operators. Positivity and its exact positive trace will establish its membership in trace class, without assuming that subtype complete. Specifically, it provides `finiteSourceOutput`, `finiteSourceOutput_eq_sum`, `finiteSourceOutput_operator_tendsto`, `finiteSourceOutput_positive`, `hasSum_sourceEntry`, `sourceEntry`, `sourceEntry_norm_le`, `sourceOperator`, `sourceOperator_positive`, `summable_sourceEntry_norm` (10 declarations in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.SourceSeries` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/SourceSeries.lean#L18-L124

import Definitions.hex_be.hex_03.Def_CVQKD_Channels_Algebra
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Theorems.hex_4e.hex_c2.Thm_CVQKD_Channels_rankOneTC_smul

/-! The actual mixed retained-Alice source is first constructed in complete
bounded operators. Positivity and its exact positive trace will establish its
membership in trace class, without assuming that subtype complete. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def sourceEntry (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G)
    (i j : Occupation (Fin n)) : TC (EveSpace (Occupation (Fin n)) G) :=
  (sourceCoeff n p i * conj (sourceCoeff n p j)) •
    crossMap (eveKet (occupationKet i)) (eveKet (occupationKet j))
      (N.map (rankOneTC (occupationKet i) (occupationKet j)))

theorem sourceEntry_norm_le (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (i j : Occupation (Fin n)) :
    ‖(sourceEntry n p N i j).val‖ ≤ 4 * (‖sourceCoeff n p i‖ * ‖sourceCoeff n p j‖) := by
  have hi : ‖eveKet (E := G) (occupationKet i)‖ ≤ 1 := by
    simpa only [occupationKet_norm] using eveKet_norm_le (E := G) (occupationKet i)
  have hj : ‖eveKet (E := G) (occupationKet j)‖ ≤ 1 := by
    simpa only [occupationKet_norm] using eveKet_norm_le (E := G) (occupationKet j)
  have hN := N.unit_cross_operator_norm_le (occupationKet i) (occupationKet j)
    (occupationKet_norm n i) (occupationKet_norm n j)
  have hx := ambientCross_norm_le (eveKet (E := G) (occupationKet i))
    (eveKet (occupationKet j)) (N.map (rankOneTC (occupationKet i) (occupationKet j))).val
  have hb : ‖ambientCross (eveKet (E := G) (occupationKet i))
      (eveKet (occupationKet j)) (N.map (rankOneTC (occupationKet i) (occupationKet j))).val‖ ≤ 4 := by
    calc
      _ ≤ (‖eveKet (E := G) (occupationKet i)‖ * ‖eveKet (E := G) (occupationKet j)‖) *
          ‖(N.map (rankOneTC (occupationKet i) (occupationKet j))).val‖ := hx
      _ ≤ (1 * 1) * 4 := by gcongr
      _ = 4 := by norm_num
  change ‖(sourceCoeff n p i * conj (sourceCoeff n p j)) •
    ambientCross (eveKet (E := G) (occupationKet i)) (eveKet (occupationKet j))
      (N.map (rankOneTC (occupationKet i) (occupationKet j))).val‖ ≤ _
  rw [norm_smul, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (norm_nonneg (sourceCoeff n p i)) (norm_nonneg (sourceCoeff n p j)))).trans_eq
      (by ring)

theorem summable_sourceEntry_norm (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Summable (fun ij : Occupation (Fin n) × Occupation (Fin n) =>
      ‖(sourceEntry n p N ij.1 ij.2).val‖) :=
  (((summable_sourceCoeff_norm n p).mul_of_nonneg (summable_sourceCoeff_norm n p)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left 4).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun ij => sourceEntry_norm_le n p N ij.1 ij.2)

def sourceOperator (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) :
    EveSpace (Occupation (Fin n)) G →L[ℂ] EveSpace (Occupation (Fin n)) G :=
  ∑' ij : Occupation (Fin n) × Occupation (Fin n), (sourceEntry n p N ij.1 ij.2).val

theorem hasSum_sourceEntry (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    HasSum (fun ij : Occupation (Fin n) × Occupation (Fin n) =>
      (sourceEntry n p N ij.1 ij.2).val) (sourceOperator n p N) :=
  (summable_sourceEntry_norm n p N).of_norm.hasSum

/-- The literal finite ancillary channel applied to the finite source vector,
then isometrically included into the full Alice/output Hilbert space. -/
def finiteSourceOutput (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    TC (EveSpace (Occupation (Fin n)) G) :=
  includeEve L (finiteAmplification N.map (CutoffIndex (Fin n) L)
    (rankOneTC (eveCutoffCoordinates L (source n p)) (eveCutoffCoordinates L (source n p))))

theorem finiteSourceOutput_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    (finiteSourceOutput n p N L).val.IsPositive := by
  let v : Blocks (CutoffIndex (Fin n) L) (Space (Fin n)) :=
    eveCutoffCoordinates L (source n p)
  have hp := N.completely_positive (CutoffIndex (Fin n) L)
    (rankOneTC v v) (isPositive_rankOne_self v)
  exact sandwich_positive (eveCutoffInclude (M := Fin n) (E := G) L).toContinuousLinearMap hp

theorem finiteSourceOutput_eq_sum (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    finiteSourceOutput n p N L =
      ∑ i ∈ cutoffSet (Fin n) L, ∑ j ∈ cutoffSet (Fin n) L, sourceEntry n p N i j := by
  change includeEve L (assemble (fun i j => N.map (block
    (rankOneTC (eveCutoffCoordinates L (source n p)) (eveCutoffCoordinates L (source n p)))
      i j))) = _
  simp only [assemble, includeEve, map_sum, cutoffSet, Finset.sum_map,
    Function.Embedding.coeFn_mk]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [block_rankOneTC, eveCutoffCoordinates_apply, source_apply,
    rankOneTC_smul, map_smul, crossMap_comp, eveCutoffInclude_insert, sourceEntry]

theorem finiteSourceOutput_operator_tendsto (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) :
    Tendsto (fun L => (finiteSourceOutput n p N L).val) atTop (nhds (sourceOperator n p N)) := by
  have h := (hasSum_sourceEntry n p N).comp (cutoffSquares_tendsto (Fin n))
  simpa only [finiteSourceOutput_eq_sum, Submodule.coe_sum,
    Function.comp_def, Finset.sum_product, SummationFilter.unconditional] using h

theorem sourceOperator_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : (sourceOperator n p N).IsPositive := by
  apply (nonneg_iff_isPositive _).mp
  exact isClosed_Ici.mem_of_tendsto (finiteSourceOutput_operator_tendsto n p N)
    (Eventually.of_forall fun L => (nonneg_iff_isPositive _).mpr (finiteSourceOutput_positive n p N L))

end CVQKD.Channels


