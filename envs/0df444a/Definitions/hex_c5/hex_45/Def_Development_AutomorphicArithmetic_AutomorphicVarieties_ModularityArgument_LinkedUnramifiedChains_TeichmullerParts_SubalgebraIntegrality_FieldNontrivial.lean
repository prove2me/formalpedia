-- Prove2me | Definitions.hex_c5.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_FieldNontrivial
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_FieldNontrivial
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T16:15:25.135117+00:00
-- url     : https://prove2.me/theorems/c545a331-338c-5d5c-850f-521b7c73b9a9
-- title:
--   Field Nontrivial
-- statement:
--   Definitions and structural lemmas for Field Nontrivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/FieldNontrivial.lean

import Definitions.hex_3a.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_HodgeTateFromSandwich
import Definitions.hex_64.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_HiComm
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Definitions.hex_36.hex_5d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSemi
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial TensorProduct
namespace UpperTheory.V.Z.J.D
section Nil
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
end Nil
section Fibre
variable {A B K M : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra B K] [Algebra A K] [IsScalarTower A B K]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
end Fibre
section Main
open UpperTheory.V.J
variable {O A B K : Type} [CommRing O] [CommRing A] [CommRing B] [Field K] [Algebra O A] [Algebra O B] [Algebra O K]
  (lam : A →ₐ[O] B) (M : Type) [AddCommGroup M] [Module B M] [Module A M] (hs : ∀ (a : A) (m : M), a • m = lam a • m)
variable (y : B →ₐ[O] K) (hann : ∀ b : B, (∀ m : M, b • m = 0) → y b = 0)
end Main
section Hecke
open UpperTheory.V.J UpperTheory.V.Hi
end Hecke
end UpperTheory.V.Z.J.D
open UpperTheory.V.Z.J.D


