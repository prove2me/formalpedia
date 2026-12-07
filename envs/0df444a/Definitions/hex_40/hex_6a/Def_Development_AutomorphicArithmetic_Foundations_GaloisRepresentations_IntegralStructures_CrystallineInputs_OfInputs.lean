-- Prove2me | Definitions.hex_40.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineInputs_OfInputs
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineInputs_OfInputs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:17.017964+00:00
-- url     : https://prove2.me/theorems/406aecc2-1a84-5fdd-905b-64c7bbcac18e
-- title:
--   Of Inputs
-- statement:
--   Definitions and structural lemmas for Of Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CrystallineInputs/OfInputs.lean

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Gal.Int.Inp
structure Inp : Prop where
  js : GlobalTheory.Published.JacquetShalikaRigidity
  gk : GlobalTheory.Published.GelfandKazhdanDual
  adm : GlobalTheory.Published.IrreducibleAdmissibleGL
  len : GlobalTheory.Published.StandardFunctorsFiniteLength
  exh : GlobalTheory.Published.LanglandsExhaustionGL
  zel : GlobalTheory.Published.ZelevinskyPolynomialRing
  gen : GlobalTheory.Published.GenericUnitaryDualGL
  ac : GlobalTheory.Published.ArthurClozelStrongTC
  hk : GlobalTheory.Published.HeckeLAdicCharacterAbove
  alg : GlobalTheory.Published.AlgebraicCharacterWD
  pst : GlobalTheory.Published.DeRhamPotSemistable
end UpperTheory.Gal.Int.Inp


