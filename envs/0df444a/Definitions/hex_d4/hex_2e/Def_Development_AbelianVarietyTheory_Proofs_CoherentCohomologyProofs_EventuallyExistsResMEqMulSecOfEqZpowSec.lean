-- Prove2me | Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:17:55.425336+00:00
-- url     : https://prove2.me/theorems/d42e9436-1bd0-4f2b-8c0e-84d94d52d39c
-- title:
--   Eventually Exists Res MEq Mul Sec Of Eq Zpow Sec
-- statement:
--   Definitions and structural lemmas for Eventually Exists Res MEq Mul Sec Of Eq Zpow Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsResMEqMulSecOfEqZpowSec.lean

import Mathlib
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
namespace GlobalTheory
namespace Twist
variable {X : Scheme.{0}} {F : X.Modules} {L : LB X} {m n : ℤ}
def zpowSec (σ : LB.Sec (lbZPow L m)) (k : ℕ) : LB.Sec (lbZPow L (k * m)) :=
  zmkGlobal (fun i => zfun σ i ^ k) fun i j => by
    have e : res (le_refl (L.U i ⊓ L.U j)) (L.g i j) = L.g i j := Units.ext (resG_self _ _)
    rw [map_pow, map_pow, zfun_rel σ i j _ inf_le_right le_rfl, e, mul_pow, mul_comm (k : ℤ),
      zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
variable [F.IsQuasicoherent]
end Twist
end GlobalTheory


