-- Prove2me | Definitions.hex_25.hex_42.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IntCastEqZeroOfDvd
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IntCastEqZeroOfDvd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T18:38:20.7092+00:00
-- url     : https://prove2.me/theorems/254232ff-15a2-5702-8cd2-59c7929cb193
-- title:
--   Int Cast Eq Zero Of Dvd
-- statement:
--   Definitions and structural lemmas for Int Cast Eq Zero Of Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/IntCastEqZeroOfDvd.lean

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_d2.hex_27.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_WcocEdge0
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ActWBOfInvariant
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f6.hex_3e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Gs
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L
section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
noncomputable def PP (X : Tower Ω ε) (l n N M : ℕ) [Fact l.Prime] [NeZero M] (gm : (ZMod l)ˣ → SL(2, ℤ)) (W : X.K)
    (e : ZMod (l ^ n) → ℕ) : X.K :=
  ∏ r₀ : (ZMod l)ˣ, ∏ γ ∈ Gs N l M,
    X.sl (ofSL (gm r₀ * liftSL _ γ)) W ^ e ((en (gm r₀ * liftSL _ γ) 0 0 : ℤ) : ZMod (l ^ n))
end SlopeTestRemainingChoices


