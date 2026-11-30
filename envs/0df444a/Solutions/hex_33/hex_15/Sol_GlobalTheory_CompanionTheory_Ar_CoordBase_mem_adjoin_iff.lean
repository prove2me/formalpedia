-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.mem_adjoin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:36.336823+00:00
-- url     : https://prove2.me/submissions/fee43c95-79ee-4793-94a7-d8c9619746dc

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Theorems.hex_0b.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_genMap_germ_val
import Theorems.hex_92.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_exists_pow_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.CoordBase
theorem _root_.solution (hT : CoordTie o ξ x) {c : κ} (hxc : x c ≠ 0) {U : X.Opens}
    (hU : IsAffineOpen U) (hmem : ∀ q : X, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩)
    (hg : genPt ξ ∈ U) (a : Ω) :
    a ∈ Algebra.adjoin o (Set.range fun j => x j / x c) ↔ ∃ b : Γ(X, U), val U hg b = a := by
  have hc : ∀ q ∈ U, genPt ξ ⤳ q := fun q hq => ((hmem q).1 hq).1
  constructor
  · intro ha
    have hreg := (hT.ring c hxc a).1 ha
    obtain ⟨n, b, hb⟩ := exists_pow_mul_mem hU hg hc 1 a
      (fun q hq _ => hreg _ ((hmem q).1 hq).2)
    exact ⟨b, by simpa using hb⟩
  · rintro ⟨b, rfl⟩
    refine (hT.ring c hxc _).2 fun p hp => ?_
    have hpU : p.1 ∈ U := (hmem p.1).2 ⟨p.2, hp⟩
    exact ⟨_, genMap_germ_val U hg p hpU b⟩
end GlobalTheory.CompanionTheory.Ar.CoordBase
