-- Prove2me | Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
-- name    : CVQKD_Discrete_Gaussian_Recovered
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:31.061205+00:00
-- url     : https://prove2.me/theorems/190caf4f-fac0-56b4-bf8d-dbd55237e2fa
-- title:
--   CVQKD definitions for Discrete / Gaussian / Recovered
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Gaussian.Recovered` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `reference`, `reference_positive`, `reference_trace`, `filteredSample` (4 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Gaussian.Recovered` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Recovered.lean#L16-L65

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

open CVQKD.Invariant
variable {n m l : ℕ} {J H E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def Instrument.reference (D : Instrument H J E) (ρ : HermitianTC H) :=
  ∑ j, diagonalBlock j (D.apply ρ)

theorem Instrument.reference_positive (D : Instrument H J E) {ρ : HermitianTC H}
    (hp : Positive ρ) : Positive (D.reference ρ) :=
  positive_finite_sum _ (fun j => diagonalBlock_positive j (D.apply_positive hp))

theorem Instrument.reference_trace (D : Instrument H J E) (ρ : HermitianTC H) :
    realTrace (D.reference ρ) = realTrace ρ := by
  rw [Instrument.reference,map_sum,← realTrace_eq_sum_diagonalBlock]
  change (trace (toTC (liftPositive D.map D.pos ρ))).re = (trace (toTC ρ)).re
  rw [liftPositive_toTC,D.tr]

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
  (hn : 0 < n) {R : ℝ} (hR : 0 < R)
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)

def filteredSample (y : Outcome n) (j : J) (r : Words n m) :=
  bobFilter hn hΛ hR (outcomeAction n (U j) y)
    (star (secondQuantizationEquiv (U j) (aliceSample L r)))

end CVQKD.Discrete


