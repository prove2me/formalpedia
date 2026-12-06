-- Prove2me | Definitions.hex_0b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_GoodPairOfInjective
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_GoodPairOfInjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:02:40.164374+00:00
-- url     : https://prove2.me/theorems/0b22c27f-2359-5bb2-bf35-fc0f2954bfe7
-- title:
--   Good Pair Of Injective
-- statement:
--   Definitions and structural lemmas for Good Pair Of Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/GoodPairOfInjective.lean

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Cu
section Inj
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {ι Γ : Type} [Group Γ]
variable {O : Type} [CommRing O] (Φ : Fr O Γ) (a : O →+* R)
end Inj
section P2M_GoodPairOfInjective_Ev
variable {l : ℕ} [Fact l.Prime]
def P2M_GoodPairOfInjective_Ev (p : Coef l → Prop) : Prop := ∃ c₁ : Coef l, ∀ c' : Coef l, c₁.O ≤ c'.O → p c'
variable (𝔞 : Amb l)
end P2M_GoodPairOfInjective_Ev


