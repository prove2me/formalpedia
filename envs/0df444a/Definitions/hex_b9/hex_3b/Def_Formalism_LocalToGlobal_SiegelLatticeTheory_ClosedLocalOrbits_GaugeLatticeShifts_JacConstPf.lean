-- Prove2me | Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:44.632422+00:00
-- url     : https://prove2.me/theorems/b93b53e3-7f73-54d3-a7f2-a0efee81d22e
-- title:
--   Jac Const Pf
-- statement:
--   Definitions and structural lemmas for Jac Const Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstPf.lean

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
abbrev N1 (k r : ℕ) : Measure (Mt k r) := Formalism.MainNotions.S.haarLie (Nset k r) 1
theorem nilradical_measure_is_haar : Formalism.MainNotions.S.IsHaarOn (Nset k r) (N1 k r) :=
  Formalism.MainNotions.BridgeCSB.haarLieN k r 1 one_ne_zero ENNReal.one_ne_top
instance sigmaFiniteNilradicalHaar : SigmaFinite (N1 k r) := (nilradical_measure_is_haar (k := k) (r := r)).1
def Jint (φ : Mt k r → ℝ≥0∞) (μW μW' : Measure (Mt k r)) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    ℝ≥0∞ :=
  ∫⁻ h, ∫⁻ h', ∫⁻ n, ∫⁻ n', φ (fun i j => (Matrix.of h * Matrix.of n * x * (Matrix.of h' * Matrix.of n')⁻¹) i j)
    ∂(N1 k r) ∂(N1 k r) ∂μW' ∂μW
def mm (A B : Mt k r) : Mt k r := fun i j => (Matrix.of A * Matrix.of B) i j
end Formalism.L2.SG.Pf.Jac
namespace Formalism.L2.SG.Pf
end Formalism.L2.SG.Pf


