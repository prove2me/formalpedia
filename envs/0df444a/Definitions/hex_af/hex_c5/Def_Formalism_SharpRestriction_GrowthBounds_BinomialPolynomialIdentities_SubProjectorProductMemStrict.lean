-- Prove2me | Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:46:05.436779+00:00
-- url     : https://prove2.me/theorems/afc53f14-597b-559f-8be9-111bd7245ae1
-- title:
--   Sub Projector Product Mem Strict
-- statement:
--   Definitions and structural lemmas for Sub Projector Product Mem Strict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
section dec
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {W : I → Submodule K V} {e : I → Module.End K V}
end dec
section main
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
def componentSum (i : κ) (pi : Set (Λ i)) : Submodule K V := ⨆ a ∈ pi, J.W i a
def projectorProduct (lam : ∀ i, Λ i) : List κ → Module.End K V
  | [] => 1
  | i :: l => J.e i (lam i) * projectorProduct lam l
def lowerLabels (lam : ∀ i, Λ i) (i : κ) : Set (Λ i) := {a | J.dom i a ∧ J.le i a (lam i)}
def strictLowerLabels (lam : ∀ i, Λ i) (i : κ) : Set (Λ i) := {a | J.dom i a ∧ J.le i a (lam i) ∧ a ≠ lam i}
def jointLowerPart (lam : ∀ i, Λ i) : Submodule K V := J.Pl ⊓ ⨅ i, componentSum J i (lowerLabels J lam i)
def strictLowerPart (lam : ∀ i, Λ i) (j : κ) : Submodule K V := jointLowerPart J lam ⊓ componentSum J j (strictLowerLabels J lam j)
def strictJointLower (lam : ∀ i, Λ i) : Submodule K V := ⨆ j, strictLowerPart J lam j
end main
section sum
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
end sum
end Formalism.MainNotions.G.ColumnFamilies


