-- Prove2me | Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
-- name    : CVQKD_VirtualSymmetry_FlagUndo
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:52.073894+00:00
-- url     : https://prove2.me/theorems/772a2b99-351d-56b5-acdc-f59fdc256c48
-- title:
--   CVQKD Gaussian definitions for VirtualSymmetry / FlagUndo
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.FlagUndo` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Controlled changes of both continuous honest records, with exact classical flag blocks. Reference blocks may be correlated with the Gaussian component and have arbitrary subnormalized masses. No block trace is divided out. Specifically, it provides `discardFlag_error_le`, `flaggedField`, `flaggedField_norm`, `flaggedField_sub`, `flaggedField_trace`, `integrable_undoFlag_error`, `integrable_undoFlag_norm`, `integral_flaggedField_norm`, `undoClassicalFlag`, `undoFlag`, and 4 further auxiliary declarations (14 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and canonical physical-transport comparisons layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.FlagUndo` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/FlagUndo.lean#L20-L209

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Controlled changes of both continuous honest records, with exact classical
flag blocks. Reference blocks may be correlated with the Gaussian component
and have arbitrary subnormalized masses. No block trace is divided out. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def flaggedField {Z : Type*} (f : J → Z → HermitianTC E) (z : Z) :
    HermitianTC (Blocks J E) := diagonalAssembly (fun j => f j z)

/-- Density pushforward when the j-th record pair is sent through U_j⁻¹.
The density is evaluated at U_j z, with both X and Y retained. -/
def undoFlag (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    HermitianTC (Blocks J E) := diagonalAssembly (fun j => f j (recordAction n (U j) z))

@[simp] theorem flaggedField_norm {Z : Type*} (f : J → Z → HermitianTC E) (z : Z) :
    ‖flaggedField f z‖ = ∑ j, ‖f j z‖ := diagonalAssembly_norm _

@[simp] theorem undoFlag_norm (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    ‖undoFlag n U f z‖ = ∑ j, ‖f j (recordAction n (U j) z)‖ := diagonalAssembly_norm _

@[simp] theorem flaggedField_sub {Z : Type*} (f g : J → Z → HermitianTC E) (z : Z) :
    flaggedField (fun j z => f j z - g j z) z = flaggedField f z - flaggedField g z :=
  diagonalAssembly_sub _ _

@[simp] theorem undoFlag_sub (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    undoFlag n U (fun j z => f j z - g j z) z = undoFlag n U f z - undoFlag n U g z :=
  diagonalAssembly_sub _ _

theorem undoFlag_positive_ae (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, ∀ᵐ z ∂volume.prod volume, Positive (f j z)) :
    ∀ᵐ z ∂volume.prod volume, Positive (undoFlag n U f z) := by
  have hj : ∀ j, ∀ᵐ z ∂volume.prod volume, Positive (f j (recordAction n (U j) z)) :=
    fun j => (recordAction_measurePreserving n (U j)).quasiMeasurePreserving.ae (hf j)
  filter_upwards [ae_all_iff.mpr hj] with z hz
  exact diagonalAssembly_positive _ hz

theorem integrable_undoFlag_norm (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => ‖f j z‖) (volume.prod volume)) :
    Integrable (fun z => ‖undoFlag n U f z‖) (volume.prod volume) := by
  simp only [undoFlag_norm]
  apply integrable_finsetSum
  intro j _
  exact (recordAction_measurePreserving n (U j)).integrable_comp_of_integrable (hf j)

theorem integral_flaggedField_norm {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f : J → Z → HermitianTC E) (hf : ∀ j, Integrable (fun z => ‖f j z‖) μ) :
    (∫ z, ‖flaggedField f z‖ ∂μ) = ∑ j, ∫ z, ‖f j z‖ ∂μ := by
  simp only [flaggedField_norm]
  exact integral_finsetSum _ (fun j _ => hf j)

@[simp] theorem flaggedField_trace {Z : Type*} (f : J → Z → HermitianTC E) (z : Z) :
    realTrace (flaggedField f z) = ∑ j, realTrace (f j z) := diagonalAssembly_trace _

@[simp] theorem undoFlag_trace (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E) (z : Outcome n × Outcome n) :
    realTrace (undoFlag n U f z) = ∑ j, realTrace (f j (recordAction n (U j) z)) :=
  diagonalAssembly_trace _

theorem integrable_undoFlag_error (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f g : J → Outcome n × Outcome n → HermitianTC E)
    (hfg : ∀ j, Integrable (fun z => ‖f j z - g j z‖) (volume.prod volume)) :
    Integrable (fun z => ‖undoFlag n U f z - undoFlag n U g z‖) (volume.prod volume) := by
  simp_rw [← undoFlag_sub]
  exact integrable_undoFlag_norm n U _ hfg

theorem discardFlag_error_le (T S : HermitianTC (Blocks J E)) :
    ‖discardFlag T - discardFlag S‖ ≤ ‖T - S‖ := by
  rw [← map_sub]
  exact discardFlag_norm_le _

/-- Apply the controlled change directly to an actual classical-flag operator
field by extracting its diagonal blocks. -/
def undoClassicalFlag (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (F : Outcome n × Outcome n → HermitianTC (Blocks J E)) :
    Outcome n × Outcome n → HermitianTC (Blocks J E) :=
  undoFlag n U (fun j z => diagonalBlock j (F z))

end CVQKD.VirtualSymmetry


