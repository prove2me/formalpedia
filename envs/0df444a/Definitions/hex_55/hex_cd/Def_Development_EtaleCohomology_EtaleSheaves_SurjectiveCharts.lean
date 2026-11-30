-- Prove2me | Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
-- name    : Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:03.818133+00:00
-- url     : https://prove2.me/theorems/55cd8e77-8d10-5bb1-b99d-837ec0b673ab
-- title:
--   Surjective Charts
-- statement:
--   Definitions and structural lemmas for Surjective Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts.lean

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LateralTheory.E.LSurjChartPf
def GraphPatch : Prop :=
  ∀ (A : Type) [CommRing A] (I : Ideal A) (A' : Type) [CommRing A'] [Algebra A A']
    (φ : A' →ₐ[A] A ⧸ I),
    (∀ q : Ideal A', q.IsPrime → RingHom.ker φ ≤ q → ∃ S' : Subalgebra A A', S'.toSubmodule.FG ∧
      ∃ r : S', r.1 ∉ q ∧ Function.Bijective (Localization.awayMap S'.val.toRingHom r)) →
    ∃ (S : Subalgebra A A') (_ : S.toSubmodule.FG) (r : S),
      IsUnit (φ r.1) ∧ Function.Bijective (Localization.awayMap S.val.toRingHom r)
def FiniteGraphChart : Prop :=
  ∀ (A : Type) [CommRing A] (I : Ideal A) (A' : Type) [CommRing A'] [Algebra A A'] [Algebra.Etale A A']
    (φ : A' →ₐ[A] A ⧸ I), ∃ (S : Subalgebra A A') (_ : S.toSubmodule.FG) (r : S),
      IsUnit (φ r.1) ∧ Function.Bijective (Localization.awayMap S.val.toRingHom r)
def FiniteChartSurj : Prop :=
  ∀ (A : Type) [CommRing A] (I : Ideal A), I ≤ Ideal.jacobson ⊥ → LateralTheory.E.LChartPf.IdemLiftInt A I →
  ∀ (A' : Type) [CommRing A'] [Algebra A A'] [Algebra.Etale A A'] (φ : A' →ₐ[A] A ⧸ I)
    (S : Subalgebra A A') (_ : S.toSubmodule.FG) (r : S),
    IsUnit (φ r.1) → Function.Bijective (Localization.awayMap S.val.toRingHom r) →
    ∃ g : A', IsUnit (φ g) ∧ Function.Surjective (algebraMap A (Localization.Away g))
end LateralTheory.E.LSurjChartPf


