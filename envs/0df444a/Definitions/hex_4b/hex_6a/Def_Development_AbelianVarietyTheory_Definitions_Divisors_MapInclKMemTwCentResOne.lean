-- Prove2me | Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:12.878384+00:00
-- url     : https://prove2.me/theorems/4b6a5683-f998-4cd6-bc3f-d7f54d36a885
-- title:
--   Map Incl KMem Tw Cent Res One
-- statement:
--   Definitions and structural lemmas for Map Incl KMem Tw Cent Res One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapInclKMemTwCentResOne.lean

import Mathlib
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
namespace GlobalTheory.LKRes.Model
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
example (n r : ℕ) : Nontrivial (KQ p K r) := by
  unfold KQ; infer_instance
def mulMap (r : ℕ) : KQ p K r →ₐ[ℚ_[p]] PadicAlgCl p :=
  Algebra.TensorProduct.productMap K.val (Qr p r).val
example (m n r : ℕ) (Kw : Fin m → IntermediateField ℚ_[p] (PadicAlgCl p)) : TopologicalSpace (GHT p m n r Kw) :=
  inferInstance
example : Q0 p = ReciprocityTheory.DiscreteGroups.LocalClassField.Q0 p := rfl
end GlobalTheory.LKRes.Model


