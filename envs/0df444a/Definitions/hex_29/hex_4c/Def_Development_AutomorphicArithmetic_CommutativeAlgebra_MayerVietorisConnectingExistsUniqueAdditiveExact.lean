-- Prove2me | Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:01:49.334073+00:00
-- url     : https://prove2.me/theorems/294c4ae1-6ecc-54f7-96e7-d32d1dbcef0b
-- title:
--   Mayer Vietoris Connecting Exists Unique Additive Exact
-- statement:
--   Definitions and structural lemmas for Mayer Vietoris Connecting Exists Unique Additive Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MayerVietorisConnectingExistsUniqueAdditiveExact.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainShortExactOfInjectiveTermsStatement
import Definitions.hex_1f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExactStatement
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
namespace UpperTheory.MVd
section Abstract
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
abbrev pb {K L M : CochainComplex C ℤ} (h : K ⟶ L) {n : ℤ} (x : Cochain L M n) : Cochain K M n :=
  (Cochain.ofHom h).comp x (zero_add n)
def zp {K L M : CochainComplex C ℤ} (h : K ⟶ L) {n : ℤ} (z : Cocycle L M n) : Cocycle K M n :=
  zcomp (Cocycle.ofHom h) z (zero_add n)
abbrev cp {K L : CochainComplex C ℤ} (h : K ⟶ L) (M : CochainComplex C ℤ) (n : ℤ) :
    CohomologyClass L M n →+ CohomologyClass K M n :=
  cpre (Cocycle.ofHom h) M n n (zero_add n)
structure MVX {P A B E : CochainComplex C ℤ} (I : CochainComplex C ℤ) (p : P ⟶ A) (q : P ⟶ B) (i : A ⟶ E) (j : B ⟶ E) :
    Prop where
  comm : p ≫ i = q ≫ j
  e1 : ∀ (n : ℤ) (γ : Cochain P I n), ∃ (α : Cochain A I n) (β : Cochain B I n), pb p α - pb q β = γ
  e2 : ∀ (n : ℤ) (α : Cochain A I n) (β : Cochain B I n), pb p α = pb q β → ∃ c : Cochain E I n, pb i c = α ∧ pb j c = β
  e3 : ∀ (n : ℤ) (c : Cochain E I n), pb i c = 0 → pb j c = 0 → c = 0
def Rel {P A B E : CochainComplex C ℤ} (I : CochainComplex C ℤ) (p : P ⟶ A) (q : P ⟶ B) (i : A ⟶ E) (j : B ⟶ E) (n : ℤ)
    (c : CohomologyClass P I n) (x : CohomologyClass E I (n + 1)) : Prop :=
  ∃ (γ : Cocycle P I n) (ζ : Cocycle E I (n + 1)) (α : Cochain A I n) (β : Cochain B I n),
    CohomologyClass.mk γ = c ∧ CohomologyClass.mk ζ = x ∧ pb p α - pb q β = γ.1 ∧
    δ n (n + 1) α = pb i ζ.1 ∧ δ n (n + 1) β = pb j ζ.1
variable {P A B E I : CochainComplex C ℤ} {p : P ⟶ A} {q : P ⟶ B} {i : A ⟶ E} {j : B ⟶ E} {n : ℤ}
end Abstract
end UpperTheory.MVd


