-- Prove2me | Definitions.hex_aa.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtDual
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:40:13.482483+00:00
-- url     : https://prove2.me/theorems/aaf845c1-40e4-5b30-9f60-e7e60ceaea7d
-- title:
--   Rt Dual
-- statement:
--   Definitions and structural lemmas for Rt Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RtDual.lean

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_96.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtFinFinite
import Definitions.hex_5a.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtPoints
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
namespace UpperTheory.V.Loc.RootDualTransport
open TrivSqZeroExt Matrix
variable {κ : Type} [CommRing κ] {m : ℕ}
def fr (κ : Type) [CommRing κ] : DualNumber κ →+* κ := (TrivSqZeroExt.fstHom κ κ κ : DualNumber κ →+* κ)
def tc (x : GG m (DualNumber κ)) : Matrix (Fin m) (Fin m) κ :=
  x.mat.map snd * ((x.left⁻¹ : GL _ _) : Matrix (Fin m) (Fin m) (DualNumber κ)).map (fr κ)
end UpperTheory.V.Loc.RootDualTransport
namespace UpperTheory.V.Loc.RootDualTransport
open TrivSqZeroExt Matrix TensorProduct
end UpperTheory.V.Loc.RootDualTransport


