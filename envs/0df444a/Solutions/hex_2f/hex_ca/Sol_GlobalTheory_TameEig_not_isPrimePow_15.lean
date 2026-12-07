-- Prove2me | solution 1 for GlobalTheory.TameEig.not_isPrimePow_15
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:53:53.112301+00:00
-- url     : https://prove2.me/submissions/4e53523c-2d4f-486c-8052-626c186c0307

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSemisimpleGaloisRepWeightsStatement
import Definitions.hex_4c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisOfUnramifiedMatchStatement
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterTrivialAtWildOfCoprimePowStatement
import Definitions.hex_4c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimitiveRootNotPrimePowMapNeOneStatement
import Definitions.hex_53.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameEig
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.TameEig
theorem _root_.solution : ¬ IsPrimePow 15 := by
  intro h
  obtain ⟨p, k, hp, -, he⟩ := (isPrimePow_nat_iff 15).1 h
  have h3 : (3:ℕ) ∣ p ^ k := by rw [he]; norm_num
  have h5 : (5:ℕ) ∣ p ^ k := by rw [he]; norm_num
  have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow h3)
  have e5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5)
  omega
end GlobalTheory.TameEig
