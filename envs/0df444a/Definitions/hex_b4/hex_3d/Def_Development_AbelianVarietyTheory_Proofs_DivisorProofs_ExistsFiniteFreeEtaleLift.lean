-- Prove2me | Definitions.hex_b4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeEtaleLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeEtaleLift
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T23:44:47.235209+00:00
-- url     : https://prove2.me/theorems/b43dd160-eb0b-59f7-ac3c-dac615cea0ff
-- title:
--   Exists Finite Free Etale Lift
-- statement:
--   Definitions and structural lemmas for Exists Finite Free Etale Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteFreeEtaleLift.lean

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_comap_eq_maximalIdeal_of_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EtaleLiftQuot
open IsLocalRing TensorProduct
def residueToQuot (R : Type) [CommRing R] [IsLocalRing R] {S : Type} [CommRing S] [Algebra R S]
    [Module.Finite R S] (n : Ideal S) [n.IsMaximal] : ResidueField R →ₐ[R] S ⧸ n :=
  Ideal.Quotient.liftₐ (maximalIdeal R) (Algebra.ofId R _) fun a ha ↦ by
    rw [← GlobalTheory.comap_eq_maximalIdeal_of_finite n] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
variable {R : Type} [CommRing R] [HenselianLocalRing R] (I : Ideal R)
abbrev algQuotResidue (hI : I ≤ maximalIdeal R) : Algebra (R ⧸ I) (ResidueField R) :=
  (Ideal.Quotient.factor hI : R ⧸ I →+* R ⧸ maximalIdeal R).toAlgebra
end GlobalTheory.EtaleLiftQuot
namespace GlobalTheory.EtaleLiftQuot
open IsLocalRing TensorProduct
end GlobalTheory.EtaleLiftQuot


