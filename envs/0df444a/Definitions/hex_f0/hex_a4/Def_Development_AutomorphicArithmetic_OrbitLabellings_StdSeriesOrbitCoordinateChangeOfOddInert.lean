-- Prove2me | Definitions.hex_f0.hex_a4.Def_Development_AutomorphicArithmetic_OrbitLabellings_StdSeriesOrbitCoordinateChangeOfOddInert
-- name    : Development_AutomorphicArithmetic_OrbitLabellings_StdSeriesOrbitCoordinateChangeOfOddInert
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:46:50.410914+00:00
-- url     : https://prove2.me/theorems/f0a4a6a7-9284-5b65-9498-77cfc23f861b
-- title:
--   Std Series Orbit Coordinate Change Of Odd Inert
-- statement:
--   Definitions and structural lemmas for Std Series Orbit Coordinate Change Of Odd Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/StdSeriesOrbitCoordinateChangeOfOddInert.lean

import Mathlib
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsFrobeniusEquivariantLocalBasisCoordinates
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd UpperTheory.G2 Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (OwOK TrDual)
open Formalism.InvariantFactorPaths.G7 (UnrOK)
namespace UpperTheory.EvenLinearSubstitution
section Alg
variable {K Lt β ι : Type} [Field K] {σ : K →+* K} {i : ℕ} {pos : Lt → ℕ → Lt}
noncomputable def gam (σ : K →+* K) (i : ℕ) (pos : Lt → ℕ → Lt) (c : K) (g : Lt → K) (r : Lt) : K :=
  ∑ m : Fin i, (σ ^ (2 * m.val)) c * g (pos r (2 * m.val))
end Alg
end UpperTheory.EvenLinearSubstitution


