-- Prove2me | Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:49.643154+00:00
-- url     : https://prove2.me/theorems/cd8dff7d-b1ba-5570-a319-46b474342b49
-- title:
--   Cut JAPRho Frame Loc
-- statement:
--   Definitions and structural lemmas for Cut JAPRho Frame Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
def InW (k r : ℕ) (z x : Fin (2 * r + k + 1) → ℂ) : Prop := inWb k r x ∧ herm (Hpk k r) x z = 0
def hh (k r : ℕ) (u x : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  x + (-(2 * herm (Hpk k r) x u / herm (Hpk k r) u u)) • u
def phi (k r : ℕ) (e₀ b : Fin (2 * r + k + 1) → ℂ) : ℂ :=
  starRingEnd ℂ (herm (Hpk k r) b e₀) /
    ((Real.sqrt (herm (Hpk k r) b b).re * ‖herm (Hpk k r) b e₀‖ : ℝ) : ℂ)
def ehat (k r : ℕ) (e₀ b : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ := phi k r e₀ b • b
def uu (k r : ℕ) (e₀ b : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ := e₀ + ehat k r e₀ b
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut


