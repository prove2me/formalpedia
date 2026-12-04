-- Prove2me | Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:30:24.24611+00:00
-- url     : https://prove2.me/theorems/62953b5c-6a54-520d-b8da-973d52d02fae
-- title:
--   Eq Zero Of Tri
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Tri, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics
open Filter Topology Matrix
namespace FlImm
variable {N e : ℕ}
def cutRows (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a c => if a ≤ b then A a c else (1 : Matrix (Fin N) (Fin N) ℂ) a c
def upT (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun c b => ((cutRows A b)⁻¹ *ᵥ Pi.single b 1) c
def dM (f : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ) (t v : Fin e → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => fderiv ℂ (fun z => f z a b) t v
end FlImm
open FlImm
end RootFieldNumerics


