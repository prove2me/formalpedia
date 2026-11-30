-- Prove2me | Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:51:27.859745+00:00
-- url     : https://prove2.me/theorems/0340b281-9208-507b-9246-48977aa4039b
-- title:
--   Cyclotomic Prime Pow Automorphism Inertial At Prime
-- statement:
--   Definitions and structural lemmas for Cyclotomic Prime Pow Automorphism Inertial At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
namespace GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
noncomputable def gen (z : K) : Algebra.adjoin ℤ ({z} : Set K) :=
  ⟨z, Algebra.subset_adjoin rfl⟩
end GlobalTheory.CycInertial


