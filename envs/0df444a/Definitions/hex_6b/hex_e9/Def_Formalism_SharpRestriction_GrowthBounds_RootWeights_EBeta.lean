-- Prove2me | Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:58:33.730056+00:00
-- url     : https://prove2.me/theorems/6be939d3-8e4d-5473-886c-41fa95ee56a4
-- title:
--   EBeta
-- statement:
--   Definitions and structural lemmas for EBeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EBeta.lean

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Classical in

def eBeta {R : Type} [CommRing R] {ι : Type} {r : ℕ} (LL : Letters ι) (S : Set ι) {k1 : Type} [CommRing k1]
    (j : R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1) :
    MvPolynomial (ι × Fin r) R →+* MvPolynomial (ι × Fin r) k1 :=
  eval₂Hom (C.comp j) fun v =>
    if v.1 ∈ S then
      (if LL.vec v.1 then ∑ a : Fin r, C (g0inv a v.2) * X (v.1, a)
       else ∑ a : Fin r, C (g0 v.2 a) * X (v.1, a))
    else X v
open Classical in

def eWt {ι : Type} {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι) (m : ι × Fin r →₀ ℕ) : ℤ :=
  m.sum fun v k => if v.2 = lastIdx r ∧ v.1 ∈ S then (if LL.vec v.1 then (k : ℤ) else -(k : ℤ)) else 0
def HSupp : Prop :=
  ∀ (R : Type) [Field R] (ι : Type) [Fintype ι] (LL : Letters ι) (r : ℕ) [NeZero r] (S : Set ι)
    (k1 : Type) [CommRing k1] (j : R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1), g0 * g0inv = 1 →
    ∀ (G : MvPolynomial (ι × Fin r) R) (th : ℤ), (th : WithTop ℤ) ≤ valS LL S G →
      ∀ m ∈ (eBeta LL S j g0 g0inv G).support, th ≤ eWt LL S m
def matA (R : Type) [CommRing R] {ι : Type} {r : ℕ} (A : Fin r → ι) :
    Matrix (Fin r) (Fin r) (MvPolynomial (ι × Fin r) R) :=
  Matrix.of fun i j : Fin r => (X (A i, j) : MvPolynomial (ι × Fin r) R)
def HCop : Prop :=
  ∀ (R : Type) [Field R] (ι : Type) (r : ℕ) [NeZero r] (A : Fin r → ι), Function.Injective A →
    (matA R A).adjugate (lastIdx r) (lastIdx r) ≠ 0 ∧
    IsRelPrime (detA (R := R) A) ((matA R A).adjugate (lastIdx r) (lastIdx r))
def E1 : Prop :=
  ∀ (R : Type) [Field R] (ι : Type) [Fintype ι] (LL : Letters ι) (r : ℕ) [NeZero r] (S : Set ι)
    (A : Fin r → ι), Function.Injective A → (∀ l, A l ∈ S ∧ LL.vec (A l) = true) →
    (∀ (d : ι → ℕ) (G : MvPolynomial (ι × Fin r) R), G ∈ Pol R r d →
      ∀ th : ℤ, (th : WithTop ℤ) ≤ valS LL S G → (degOther LL S A d : ℤ) < th →
        (detA (R := R) A) ^ (th - degOther LL S A d).toNat ∣ G)
end Formalism.MainNotions.G.GLWeightTheory


