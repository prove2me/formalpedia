-- Prove2me | Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:12:14.394554+00:00
-- url     : https://prove2.me/theorems/3bce607a-e246-58c5-947b-15e7db0b6b97
-- title:
--   Tuned Sheaf
-- statement:
--   Definitions and structural lemmas for Tuned Sheaf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/MaximalContactHypersurfaces/TunedSheaf.lean

import Mathlib
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_a7.hex_dc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_SpanSingletonProduct
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory
namespace FunctorialResolution.EmbeddedResolution
variable {X : Scheme.{u}}
def OrderLE (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, orderAt I x ≤ (m : ℕ∞)
structure MaxOrderEq (I : X.IdealSheafData) (m : ℕ) : Prop where
  orderLE : OrderLE I m
  coSupport_nonempty : (orderAtLeastLocus I m).Nonempty
def lcmUpTo (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1
def tuningExponent (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * lcmUpTo m
noncomputable def tunedSheaf (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => derivIdealSheafIterate k p j I ^ (c.1 j))).prod
noncomputable def balancedTunedSheaf (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  tunedSheaf k p I m (tuningExponent m)
def TunedSheafSuccLe : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, tunedSheaf k p I m (s + 1) ≤ tunedSheaf k p I m s
def TunedSheafMulLeAdd : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s t : ℕ, tunedSheaf k p I m s * tunedSheaf k p I m t ≤ tunedSheaf k p I m (s + t)
def DerivIdealSheafTunedSheafSucc : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, derivIdealSheaf k p (tunedSheaf k p I m (s + 1)) = tunedSheaf k p I m s
def MaxContactIdealTunedSheafEq : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s →
      derivIdealSheafIterate k p (s - 1) (tunedSheaf k p I m s) =
        derivIdealSheafIterate k p (m - 1) I
def IsMaxContactInvariantTunedSheaf : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s →
      derivIdealSheafIterate k p (s - 1) (tunedSheaf k p I m s) *
          derivIdealSheaf k p (tunedSheaf k p I m s) ≤ tunedSheaf k p I m s
def TunedSheafMulEqAdd : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ r t : ℕ, (m - 1) * lcmUpTo m ≤ t →
      tunedSheaf k p I m (r * lcmUpTo m) * tunedSheaf k p I m t =
        tunedSheaf k p I m (r * lcmUpTo m + t)
def TunedSheafPowEqMul : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      tunedSheaf k p I m (r * lcmUpTo m) ^ j = tunedSheaf k p I m (j * (r * lcmUpTo m))
def IsDerivBalancedTunedSheafMulLcm : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * lcmUpTo m →
      derivIdealSheafIterate k p i (tunedSheaf k p I m (r * lcmUpTo m)) ^ (r * lcmUpTo m) ≤
        tunedSheaf k p I m (r * lcmUpTo m) ^ (r * lcmUpTo m - i)
def CoSupportTunedSheafEqAndOrderLE : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s →
      orderAtLeastLocus (tunedSheaf k p I m s) s = orderAtLeastLocus I m ∧ OrderLE (tunedSheaf k p I m s) s
def IsMarkedIffOfPowLeOfLeTunedSheaf : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ tunedSheaf k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : BlowupSequenceData X),
        (d.IsMarked p I m E ↔ d.IsMarked p J (m * s) E) ∧
        (d.IsMarked p I m E → ∀ i : ℕ, i ≤ d.length →
          orderAtLeastLocus (d.controlledTransform J (m * s) i) (m * s) = orderAtLeastLocus (d.controlledTransform I m i) m)
def IsMarkedIffBalancedTunedSheaf : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ (E : List X.IdealSheafData) (d : BlowupSequenceData X),
      (d.IsMarked p I m E ↔ d.IsMarked p (balancedTunedSheaf k p I m) (tuningExponent m) E) ∧
      (d.IsMarked p I m E → ∀ i : ℕ, i ≤ d.length →
        orderAtLeastLocus (d.controlledTransform (balancedTunedSheaf k p I m) (tuningExponent m) i) (tuningExponent m) =
          orderAtLeastLocus (d.controlledTransform I m i) m) ∧
      (derivIdealSheafIterate k p (tuningExponent m - 1) (balancedTunedSheaf k p I m) *
          derivIdealSheaf k p (balancedTunedSheaf k p I m) ≤ balancedTunedSheaf k p I m) ∧
      (∀ i : ℕ, i < tuningExponent m →
        derivIdealSheafIterate k p i (balancedTunedSheaf k p I m) ^ tuningExponent m ≤
          balancedTunedSheaf k p I m ^ (tuningExponent m - i))
structure TunedSheafProperties : Prop where
  isMarked_tuned_iff : IsMarkedIffBalancedTunedSheaf.{u}
  tunedSheaf_succ_le : TunedSheafSuccLe.{u}
  tunedSheaf_mul_le : TunedSheafMulLeAdd.{u}
  derivIdealSheaf_tunedSheaf_succ : DerivIdealSheafTunedSheafSucc.{u}
  derivIdealSheafIter_pred_tunedSheaf : MaxContactIdealTunedSheafEq.{u}
  derivIdealSheafIter_mul_derivIdealSheaf_le_tunedSheaf : IsMaxContactInvariantTunedSheaf.{u}
  tunedSheaf_mul_eq : TunedSheafMulEqAdd.{u}
  tunedSheaf_pow : TunedSheafPowEqMul.{u}
  derivIdealSheafIter_tunedSheaf_pow_le : IsDerivBalancedTunedSheafMulLcm.{u}
  coSupport_tunedSheaf_eq_and_orderLE : CoSupportTunedSheafEqAndOrderLE.{u}
  isMarked_iff_of_pow_le_of_le_tunedSheaf : IsMarkedIffOfPowLeOfLeTunedSheaf.{u}
end FunctorialResolution.EmbeddedResolution


