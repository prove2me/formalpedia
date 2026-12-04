-- Prove2me | Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:35.743577+00:00
-- url     : https://prove2.me/theorems/8b8217b6-29cd-5407-bb16-8bcb615a6dd4
-- title:
--   Rules On Pb T
-- statement:
--   Definitions and structural lemmas for Rules On Pb T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section nl
variable {k : ℕ}
def cL {j ρ : ℕ} (a : Fin j → ℂ) : Fin (2 * ρ + k + 1) → Fin j → ℂ :=
  fun v α => if v.val = 2 * ρ + k then a (Fin.rev α) else 0
end nl
section tower
variable {k : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end tower
end Formalism.FourierDecayAlt.P.PBQ


