-- Prove2me | Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:59.488895+00:00
-- url     : https://prove2.me/theorems/d9cea402-6b42-48ff-93b4-58d8040049b4
-- title:
--   Ur Pkg Nonempty
-- statement:
--   Definitions and structural lemmas for Ur Pkg Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UrPkgNonempty.lean

import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_0f.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_int_20e4d913da1f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open Ur IsLocalRing
structure UrPkg (l : ℕ) [Fact l.Prime] (O0 : Type) [CommRing O0] : Type 1 where
  O : Type
  [crO : CommRing O]
  [domO : IsDomain O]
  [dvrO : IsDiscreteValuationRing O]
  [algO : Algebra O0 O]
  O_inj : Function.Injective (algebraMap O0 O)
  O_l : ((l : ℕ) : O) ∈ IsLocalRing.maximalIdeal O
  [topO : TopologicalSpace O]
  [trO : IsTopologicalRing O]
  O_adic : IsAdic (IsLocalRing.maximalIdeal O)
  resO_ac : IsAlgClosed (IsLocalRing.ResidueField O)
  O_complete : IsAdicComplete (IsLocalRing.maximalIdeal O) O
  Ok : ℕ → Type
  [crOk : ∀ k, CommRing (Ok k)]
  [domOk : ∀ k, IsDomain (Ok k)]
  [dvrOk : ∀ k, IsDiscreteValuationRing (Ok k)]
  [algOk : ∀ k, Algebra O (Ok k)]
  Ok_inj : ∀ k, Function.Injective (algebraMap O (Ok k))
  Ok_fin : ∀ k, Module.Finite O (Ok k)
  zk : ∀ k, (Ok k)ˣ
  zk_prim : ∀ k, IsPrimitiveRoot ((zk k : Ok k)) (l ^ k)
  Ok_gen : ∀ k (x : FractionRing (Ok k)), ∃ p : Polynomial O, ∃ d : O, d ≠ 0 ∧
    x * algebraMap (Ok k) (FractionRing (Ok k)) (algebraMap O (Ok k) d) =
      algebraMap (Ok k) (FractionRing (Ok k)) (Polynomial.aeval (zk k : Ok k) p)
  iC : FractionRing O →+* ℂ_[l]
  iC_int : ∀ x : FractionRing O, ‖iC x‖ ≤ 1 ↔ x ∈ (algebraMap O (FractionRing O)).range
end Formalism.BasicNotions.Examples₂


