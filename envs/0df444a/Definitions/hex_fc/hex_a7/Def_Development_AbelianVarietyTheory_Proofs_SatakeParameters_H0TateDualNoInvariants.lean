-- Prove2me | Definitions.hex_fc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariants
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariants
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:16:47.783979+00:00
-- url     : https://prove2.me/theorems/fca7d08d-1a14-5df3-8ab5-95300f412f4d
-- title:
--   H0 Tate Dual No Invariants
-- statement:
--   Definitions and structural lemmas for H0 Tate Dual No Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0TateDualNoInvariants.lean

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
noncomputable section
namespace GlobalTheory.TateDualCoef
open GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts TensorProduct
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
def coordEquiv :
    TensorProduct (N.O i) (Module.Dual (N.O i) (Fin R.r → N.O i)) (Kf N i) ≃ₗ[N.O i] (Fin R.r → Kf N i) :=
  (TensorProduct.congr (Pi.basisFun (N.O i) (Fin R.r)).dualBasis.equivFun (LinearEquiv.refl _ _)) ≪≫ₗ
    TensorProduct.comm (N.O i) (Fin R.r → N.O i) (Kf N i) ≪≫ₗ
      TensorProduct.piScalarRight (N.O i) (N.O i) (Kf N i) (Fin R.r)
end GlobalTheory.TateDualCoef


