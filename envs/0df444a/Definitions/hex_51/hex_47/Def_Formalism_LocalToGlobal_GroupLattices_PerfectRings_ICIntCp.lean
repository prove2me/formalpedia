-- Prove2me | Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
-- name    : Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:26:54.653439+00:00
-- url     : https://prove2.me/theorems/5147c960-4cc1-5f5c-bfa1-dfbe575e179c
-- title:
--   ICInt Cp
-- statement:
--   Definitions and structural lemmas for ICInt Cp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ICIntCp.lean

import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C]
  (f : K0 p →+* C)
def iC : Kc p →+* C :=
  letI : Algebra (K0 p) C := f.toAlgebra
  (IsAlgClosed.lift : Kc p →ₐ[K0 p] C).toRingHom
variable (hf : ∀ x : WW p, ‖f (algebraMap (WW p) (K0 p) x)‖ ≤ 1)
include hf
omit hf
end Formalism.L2.G
namespace Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [hp : Fact p.Prime]
end Formalism.L2.G


