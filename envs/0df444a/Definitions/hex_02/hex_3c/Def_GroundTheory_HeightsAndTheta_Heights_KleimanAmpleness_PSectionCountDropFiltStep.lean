-- Prove2me | Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:13:30.405796+00:00
-- url     : https://prove2.me/theorems/023cc81c-f030-4c88-b7f9-98fbaa5e7254
-- title:
--   PSection Count Drop Filt Step
-- statement:
--   Definitions and structural lemmas for PSection Count Drop Filt Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
namespace SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
section CechZero
variable {n : ℕ} {U : Finset (Fin n)} {R : Type*} [CommRing R] {G : Cell U → Type*}
  [∀ I, AddCommGroup (G I)] [∀ I, Module R (G I)] {ρ : ∀ I J : Cell U, I.1 ⊆ J.1 → G I →ₗ[R] G J}
def toH0 : LinearMap.ker (Cech.d G ρ 0) →ₗ[R] Cech.H G ρ 0 := Submodule.mkQ _
end CechZero
end SectionCount.Drop.Filt.Step
end
end GroundTheory.Heights₂.Heights.Kleiman


