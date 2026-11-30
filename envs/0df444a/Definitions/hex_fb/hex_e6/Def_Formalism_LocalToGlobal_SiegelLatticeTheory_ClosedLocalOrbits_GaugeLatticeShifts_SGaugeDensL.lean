-- Prove2me | Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:36:40.459827+00:00
-- url     : https://prove2.me/theorems/fbe6126c-821a-4e12-8f4a-344f06040860
-- title:
--   SGauge Dens L
-- statement:
--   Definitions and structural lemmas for SGauge Dens L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
namespace Formalism.MainNotions.S.Gauge
variable {n : ℕ}
section LogChart
open scoped Matrix.Norms.Operator
abbrev MxC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
theorem hasStrict_expM :
    HasStrictFDerivAt (fun X : MxC n => NormedSpace.exp X)
      ((ContinuousLinearEquiv.refl ℝ (MxC n) : MxC n ≃L[ℝ] MxC n) : MxC n →L[ℝ] MxC n) 0 := by
  exact hasStrictFDerivAt_exp_zero
def eX (n : ℕ) : OpenPartialHomeomorph (MxC n) (MxC n) := (hasStrict_expM (n := n)).toOpenPartialHomeomorph _
def logM (n : ℕ) : MxC n → MxC n := (eX n).symm
def invD (n : ℕ) : Set (MxC n) :=
  (fun X => fderiv ℝ (fun Y : MxC n => NormedSpace.exp Y) X) ⁻¹' Set.range ((↑) : (MxC n ≃L[ℝ] MxC n) → MxC n →L[ℝ] MxC n)
def fJ (ε : Fin n → Bool) (X : MxC n) : MxC n := -(Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε)
def sOne (ε : Fin n → Bool) : Set (MxC n) := (eX n).source ∩ invD n ∩ fJ ε ⁻¹' (eX n).source
def tOne (ε : Fin n → Bool) : Set (MxC n) := (eX n).target ∩ logM n ⁻¹' sOne ε
def cM (ε : Fin n → Bool) : MxC n →L[ℝ] EL ε :=
  (((obG ε).repr.toContinuousLinearEquiv : gLie ε →L[ℝ] EL ε).comp (gLie ε).orthogonalProjectionOnto).comp
    (LinearMap.toContinuousLinearMap (realL n))
end LogChart
end Formalism.MainNotions.S.Gauge


