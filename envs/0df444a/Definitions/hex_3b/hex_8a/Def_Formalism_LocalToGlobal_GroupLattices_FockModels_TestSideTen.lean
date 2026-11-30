-- Prove2me | Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:04:38.355443+00:00
-- url     : https://prove2.me/theorems/3b8aa9e6-b267-5ac8-9708-468ed898ec03
-- title:
--   Test Side Ten
-- statement:
--   Definitions and structural lemmas for Test Side Ten, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideTen.lean

import Definitions.hex_85.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideDef
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
section Ten
variable {Kf : Type} [Field Kf] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}
end Ten
section Dual
variable {Kf : Type} [Field Kf]
def dualB {V : Type} [AddCommGroup V] [Module Kf V] {I : Type} [Fintype I] [DecidableEq I]
    (β : V ≃ₗ[Kf] Module.Dual Kf V) (Z : Module.Basis I Kf V) : Module.Basis I Kf V :=
  Z.dualBasis.map β.symm
end Dual
section Psi
variable {Kf : Type} [Field Kf] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}
end Psi
end Formalism.L2.G.Model


