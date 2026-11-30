-- Prove2me | Definitions.hex_e6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariants
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariants
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:25:03.973836+00:00
-- url     : https://prove2.me/theorems/e6c00e37-e0bb-4669-85d1-297bd0fa8bbc
-- title:
--   H0 Weight Part No Invariants
-- statement:
--   Definitions and structural lemmas for H0 Weight Part No Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0WeightPartNoInvariants.lean

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.Ggeo.WpKInv
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
def toPi (i : N.Loc) :
    TensorProduct (N.O i) (Fin R.r → N.O i) (FractionRing (N.O i)) ≃ₗ[N.O i] (Fin R.r → Kf N i) :=
  (TensorProduct.comm (N.O i) _ _).trans
    (TensorProduct.piScalarRight (N.O i) (N.O i) (FractionRing (N.O i)) (Fin R.r))
end GlobalTheory.Ggeo.WpKInv


