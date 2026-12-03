-- Prove2me | Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:03:13.129986+00:00
-- url     : https://prove2.me/theorems/e317a135-c832-5c1f-88e1-72be75132e33
-- title:
--   Twist Choice Example
-- statement:
--   Definitions and structural lemmas for Twist Choice Example, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
  {fc : DefSub A → DefFace Bs}
structure RefInputs (X : CxData A) (cr : Crd A fc) : Prop where

  M_lat : ∀ j, Submodule.IsLattice K (X.M false j)

  T_lat : ∀ j, Submodule.IsLattice K ((lv (fc X.zs) false).Tl j Bs.μ0)

  form_nondeg : ∀ j, ((lv (fc X.zs) false).HT j Bs.μ0).det ≠ 0

  w_inj : ∀ j, Function.Injective (X.w0C false j)

  theta_inj : ∀ j, Function.Injective (X.tC cr false j Bs.μ0)

  theta_range : ∀ j, LinearMap.range (X.tC cr false j Bs.μ0) = LinearMap.range (X.w0C false j)

  theta_rat : ∀ j, IsRat Bs.v0.embedding (X.liftMatC cr false j Bs.μ0)
def ContentSupport (N : IndefNum Bs) (X'' : ℝ) (d g₁ g₂ : ℕ) : Prop :=
  ∀ w j, N.F0 w j ≠ 0 → (plc w : ℝ) ≤ X'' ∨ plc w = d ∨ plc w = g₁ ∨ plc w = g₂
def retuple (X : CxData A) (μ : HeightOneSpectrum (𝓞 K) → Bs.Tup) (Tw : Finset (HeightOneSpectrum (𝓞 K))) : CxData A :=
  { X with μ := μ, Tw := Tw }
def TwistChoice (X : CxData A) (cr : Crd A fc) (N : IndefNum Bs) (tw : HeightOneSpectrum (𝓞 K) → Bs.Tup) : Prop :=
  (∀ w, X.W1 cr N w → tw w ≠ Bs.μ0) ∧ ∀ w, X.W1 cr N w → tw (conjPl w) = tw w
def FinAt (X : CxData A) (cr : Crd A fc) (N : IndefNum Bs) : Prop :=
  {w | X.W1 cr N w}.Finite ∧ (∀ w, X.W1 cr N (conjPl w) ↔ X.W1 cr N w) ∧
    ∀ tw, TwistChoice X cr N tw →
      ∃ (μ : HeightOneSpectrum (𝓞 K) → Bs.Tup) (Tw : Finset (HeightOneSpectrum (𝓞 K))), (retuple X μ Tw).MuDef cr N tw
def FinLemma : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (Bs : DefBase K) (A : DefAmb Bs) (fc : DefSub A → DefFace Bs)
    (X : CxData A) (cr : Crd A fc) (N : IndefNum Bs) (X'' : ℝ) (d g₁ g₂ : ℕ),
    RefInputs X cr → ContentSupport N X'' d g₁ g₂ → FinAt X cr N
def FiveSet (X : CxData A) (cr : Crd A fc) (N : IndefNum Bs) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ j, (X.data cr false).Iw j Bs.μ0 w ≠ 0 ∨ (X.data cr false).Iw j Bs.μ0 (conjPl w) ≠ 0 ∨
    jw ((lv (fc X.zs) false).HT j Bs.μ0) w ((lv (fc X.zs) false).Tl j Bs.μ0) ≠ 0 ∨ N.F0 w j ≠ 0 ∨ N.F0 (conjPl w) j ≠ 0
namespace Examples₂
variable (K) (v0 : InfinitePlace K)
def base : DefBase K := ⟨⊤, v0, Bool, false, Unit, inferInstance, Unit, inferInstance⟩
def stdLat : Submodule (𝓞 K) (Fin 1 → K) := Submodule.span (𝓞 K) (Set.range (Pi.basisFun K (Fin 1)))
def amb : DefAmb (base K v0) :=
  ⟨fun _ => K, fun _ => inferInstance, fun _ => inferInstance, fun _ => Unit, fun _ _ => 1, fun _ => ⊤,
    fun _ _ => K, fun _ _ => inferInstance, fun _ _ => inferInstance, fun _ _ => Unit, fun _ _ _ => 1, fun _ _ => ⊤⟩
def side : DefSide (base K v0) :=
  ⟨fun _ => 1, fun _ => 1, fun _ => stdLat K, fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ _ => ⊤,
    fun _ _ => 1, fun _ _ => 2, fun _ _ _ => 1, fun _ _ => stdLat K, fun _ _ _ => ⊤⟩
def face : DefSub (amb K v0) → DefFace (base K v0) := fun _ =>
  ⟨side K v0, side K v0, ⟨Empty, fun _ => 0, fun u => u.elim, fun u => u.elim⟩,
    ⟨ℂ, inferInstance, inferInstance, fun u => u.elim, ⊤⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def crd : Crd (amb K v0) (face K v0) where
  toR _ b _ := match b with
    | false => (LinearMap.proj 0 : (Fin 1 → K) →ₗ[K] K)
    | true => (LinearMap.proj 0 : (Fin 1 → K) →ₗ[K] K)
  toL _ b _ _ := match b with
    | false => (LinearMap.proj 0 : (Fin 1 → K) →ₗ[K] K)
    | true => (LinearMap.proj 0 : (Fin 1 → K) →ₗ[K] K)
def cx : CxData (amb K v0) where
  FC _ := ℂ
  jR _ := v0.embedding.toSemilinearMap
  EE := ℂ
  Θ _ := LinearMap.id
  EEp _ := ⊤
  EEl _ := ⊤
  FLC _ _ := ℂ
  jL _ _ := v0.embedding.toSemilinearMap
  W _ := ℂ
  θ' _ _ := LinearMap.id
  Wp _ _ := ⊤
  dW _ _ := 1
  WC _ _ _ := ℂ
  bW _ _ _ _ := 1
  eW _ _ := LinearMap.id
  M _ _ := stdLat K
  nP _ := 1
  μ _ := false
  Tw := ∅
  κ _ := 1
  lam _ _ _ _ := 1
  err0 _ _ := 0
end Examples₂
end GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample


