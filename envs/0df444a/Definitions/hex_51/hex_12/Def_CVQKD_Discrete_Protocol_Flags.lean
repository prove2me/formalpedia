-- Prove2me | Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
-- name    : CVQKD_Discrete_Protocol_Flags
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:53:00.556349+00:00
-- url     : https://prove2.me/theorems/511284e5-4018-5160-8dfa-c296dc199952
-- title:
--   CVQKD definitions for Discrete / Protocol / Flags
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Flags` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Instrument`, `apply`, `apply_positive`, `outputField`, `positive_finite_sum`, `postMap` (6 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Flags` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Flags.lean#L22-L54

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]

structure Instrument (H J E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype J] where
  map : TC H →ₗ[ℂ] TC (Blocks J E)
  pos : ∀ X, X.val.IsPositive → (map X).val.IsPositive
  tr : ∀ X, trace (map X) = trace X

variable (D : Instrument H J E) (U : J → ModeUnitary n)

def Instrument.apply : HermitianTC H →L[ℝ] HermitianTC (Blocks J E) :=
  positiveMapCLM (liftPositive D.map D.pos) (fun _ h => liftPositive_positive D.map D.pos h)
    zero_le_one (fun X _ => by
      change (trace (toTC (liftPositive D.map D.pos X))).re ≤ 1 * (trace (toTC X)).re
      rw [liftPositive_toTC,D.tr,one_mul])

theorem Instrument.apply_positive {X : HermitianTC H} (hx : Positive X) :
    Positive (D.apply X) := liftPositive_positive D.map D.pos hx

def postMap (z : Sample n m) : HermitianTC (Joint n H) →ₗ[ℝ] HermitianTC E :=
  if z.1 ∈ T.accepted z.2 then
    ∑ j, ((diagonalBlock j).comp D.apply).toLinearMap.comp
      (sandwichMap (eveBra (abAction n (U j) (recordSample L z.2 z.1))))
  else 0

def outputField (ψ : Joint n H) (z : Sample n m) : HermitianTC E :=
  postMap T L D U z (rankOneHermitian ψ)

omit [CompleteSpace E] in
theorem positive_finite_sum (g : J → HermitianTC E) (hg : ∀ j, Positive (g j)) :
    Positive (∑ j, g j) := by
  unfold Positive
  rw [map_sum]
  exact ContinuousLinearMap.isPositive_sum Finset.univ (fun j _ => hg j)

end CVQKD.Discrete


