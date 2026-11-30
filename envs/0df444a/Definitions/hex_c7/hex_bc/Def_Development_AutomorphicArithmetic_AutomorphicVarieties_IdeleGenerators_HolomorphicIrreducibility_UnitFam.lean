-- Prove2me | Definitions.hex_c7.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UnitFam
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UnitFam
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:35.062664+00:00
-- url     : https://prove2.me/theorems/c7bc1b1c-fb45-42cb-b01c-51a9d5cc8e94
-- title:
--   Unit Fam
-- statement:
--   Definitions and structural lemmas for Unit Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/UnitFam.lean

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_cc.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_TsumNormEisensteinTranslate
import Definitions.hex_9e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisSlash
import Definitions.hex_9e.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisVan
import Definitions.hex_ee.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisCoef
import Definitions.hex_70.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EulerianNumeratorThree
import Definitions.hex_ca.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_LevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual Polynomial CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af
open scoped MatrixGroups ModularForm
namespace UpperTheory.V.Sd
section
variable {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {N : ℕ} [NeZero N]
structure Good (k : ℤ) (f : (ZMod N)ˣ → ℍ → ℂ) : Prop where
  mf : ∀ a, ∃ F : ModularForm (Gamma1 N) k, (F : ℍ → ℂ) = f a
  fam : ∀ (a b : (ZMod N)ˣ) (γ : SL(2, ℤ)), γ ∈ Gamma0 N → (b : ZMod N) = a * ((γ 1 1 : ℤ) : ZMod N) →
    f a ∣[k] γ = f b
  int : ∀ a, IntQ ι (f a)
variable {ι}
def rt (ι : Qbar l ≃+* ℂ) (a : ZMod N) : Qbar l := ι.symm (ZMod.stdAddChar a : ℂ)
end
end UpperTheory.V.Sd


