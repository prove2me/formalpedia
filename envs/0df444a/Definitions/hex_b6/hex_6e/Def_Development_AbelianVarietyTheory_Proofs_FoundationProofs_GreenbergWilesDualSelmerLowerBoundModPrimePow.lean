-- Prove2me | Definitions.hex_b6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergWilesDualSelmerLowerBoundModPrimePow
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergWilesDualSelmerLowerBoundModPrimePow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T17:32:32.827717+00:00
-- url     : https://prove2.me/theorems/b66eaf40-b007-550d-aa41-2eb27e9abcd2
-- title:
--   Greenberg Wiles Dual Selmer Lower Bound Mod Prime Pow
-- statement:
--   Definitions and structural lemmas for Greenberg Wiles Dual Selmer Lower Bound Mod Prime Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GreenbergWilesDualSelmerLowerBoundModPrimePow.lean

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_34.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedH1CardInvariants
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_c8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerModPrimePowInjectsResidualSelmerStatement
import Definitions.hex_ed.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualSelmerClassesGiveNoncohomologousCochainsStatement
import Definitions.hex_0e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardOrdinaryLocalConditionModPrimePowLeConstMulStatement
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGaloisInvariantsOrdinaryRankTwoModPowBoundedStatement
import Definitions.hex_1f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ArchimedeanInvariantsCardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
namespace GlobalTheory.Ord2.GwIneq
end GlobalTheory.Ord2.GwIneq


