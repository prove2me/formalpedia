-- Prove2me | Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:20:06.690405+00:00
-- url     : https://prove2.me/theorems/dd233c13-7ffe-5a5d-8186-97f120bc66a0
-- title:
--   Is Weakly Regular Pair Mod One Left
-- statement:
--   Definitions and structural lemmas for Is Weakly Regular Pair Mod One Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/IsWeaklyRegularPairModOneLeft.lean

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace UpperTheory.V.AlgebraTools.Conn
def Reg2 {A : Type} [CommRing A] (J : Ideal A) (u v : A) : Prop :=
  (∀ a, u * a ∈ J → a ∈ J) ∧ ∀ a, v * a ∈ J ⊔ Ideal.span {u} → a ∈ J ⊔ Ideal.span {u}
def ConnOn {R : Type} [CommRing R] (a : Ideal R) (k : WithBot ℕ∞) : Prop :=
  ∀ I : Ideal R, a ≤ I → ringKrullDim (R ⧸ I) < k →
    IsConnected (PrimeSpectrum.zeroLocus (a : Set R) \ PrimeSpectrum.zeroLocus (I : Set R))
structure IsBase (A : Type) [CommRing A] [IsLocalRing A] : Prop where
  dom : IsDomain A
  normal : IsIntegrallyClosed A
  cm : ReciprocityTheory.CA.IsCM A
  complete : IsAdicComplete (maximalIdeal A) A
def HasBase (R : Type) [CommRing R] : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (i : A →+* R),
    IsBase A ∧ Function.Injective i ∧ i.Finite
def CohenType (R : Type) [CommRing R] : Prop :=
  ∀ p : Ideal R, p.IsPrime → HasBase (R ⧸ p)
end UpperTheory.V.AlgebraTools.Conn


