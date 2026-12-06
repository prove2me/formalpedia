-- Prove2me | Definitions.hex_3d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentRadicalFlagStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentRadicalFlagStabilizer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:03:46.606998+00:00
-- url     : https://prove2.me/theorems/3d9ab804-b2a5-56aa-8827-b56dc968fd51
-- title:
--   Unipotent Radical Flag Stabilizer
-- statement:
--   Definitions and structural lemmas for Unipotent Radical Flag Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentRadicalFlagStabilizer.lean

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLowerBlockFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.ConjugateSelfDual GlobalTheory.Cong
namespace GlobalTheory.UnipFlag
open Matrix
variable {k : Type} [Field k] {a s : ℕ} {d : Fin s → ℕ}
def lowSpan (e : (Σ i, Fin (d i)) ≃ Fin a) (c : Fin s) : Submodule k (Fin a → k) :=
  GlobalTheory.LowerBlockFlag.f0 e c
end GlobalTheory.UnipFlag


