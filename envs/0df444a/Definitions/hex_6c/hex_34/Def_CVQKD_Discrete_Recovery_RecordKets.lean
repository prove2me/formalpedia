-- Prove2me | Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
-- name    : CVQKD_Discrete_Recovery_RecordKets
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:37:42.778778+00:00
-- url     : https://prove2.me/theorems/6c34d1b3-d5c1-5fa5-b185-73530310c9bf
-- title:
--   CVQKD definitions for Discrete / Recovery / RecordKets
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.RecordKets` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal product kets on the full AB occupation indices. Bob's recorded coordinate y represents the coherent ket with amplitude conjugate(y). Specifically, it provides `aliceTuple`, `continuous_recordSample`, `continuous_recordVector`, `packRows`, `packRows_apply`, `recordSample`, `recordVector` (7 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.RecordKets` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/RecordKets.lean#L16-L116

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m : ℕ}

def aliceTuple (n : ℕ) : TupleSpace n →L[ℂ] Space (Fin n) :=
  (occupationReindex (outcomeOccupationCopies n)).toLinearIsometry.toContinuousLinearMap

def packRows (y : Outcome n) : TupleSpace n →L[ℂ] Space (ABModes n) :=
  (occupationReindex (finiteCopyOccupationPair n).symm).toLinearIsometry.toContinuousLinearMap.comp
    ((joinKet.flip (opticalCoherent (conjugateFiniteCopyOutcome n y))).comp (aliceTuple n))

def recordSample (L : Levels m →L[ℂ] Levels m) (r : Fin n → Fin m) (y : Outcome n) :
    Space (ABModes n) := packRows y (tupleSample L r)

theorem packRows_apply (y : Outcome n) (u : TupleSpace n) (i j : Occupation (Fin n)) :
    packRows y u (finiteCopyOccupationPair n (i,j)) =
      aliceTuple n u i * opticalCoeff (conjugateFiniteCopyOutcome n y) j := by
  change occupationProduct (aliceTuple n u) (opticalCoherent (conjugateFiniteCopyOutcome n y))
    ((finiteCopyOccupationPair n).symm (finiteCopyOccupationPair n (i,j))) = _
  rw [Equiv.symm_apply_apply, occupationProduct_apply, opticalCoherent_apply]

theorem continuous_recordSample (L : Levels m →L[ℂ] Levels m) (r : Fin n → Fin m) :
    Continuous (recordSample L r) := by
  have hc : Continuous (conjugateFiniteCopyOutcome n) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i =>
      (PiLp.continuous_apply 2 _ i).star))
  exact (occupationReindex (finiteCopyOccupationPair n).symm).continuous.comp
    ((joinKet (aliceTuple n (tupleSample L r))).continuous.comp
      (continuous_opticalCoherent.comp hc))

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def recordVector (ψ : EveSpace (Occupation (ABModes n)) H) (z : Outcome n × Outcome n) : H :=
  eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ

theorem continuous_recordVector (ψ : EveSpace (Occupation (ABModes n)) H) :
    Continuous (recordVector ψ) :=
  (continuous_opticalBra_apply ψ).comp (continuous_recordAmplitude n)

end CVQKD.Discrete


