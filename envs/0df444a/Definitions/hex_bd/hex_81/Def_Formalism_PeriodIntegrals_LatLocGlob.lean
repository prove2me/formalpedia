-- Prove2me | Definitions.hex_bd.hex_81.Def_Formalism_PeriodIntegrals_LatLocGlob
-- name    : Formalism_PeriodIntegrals_LatLocGlob
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T01:44:47.022332+00:00
-- url     : https://prove2.me/theorems/bd817cd9-583d-432f-be1a-bd9d6d5c1f55
-- title:
--   Lat Loc Glob
-- statement:
--   Definitions and structural lemmas for Lat Loc Glob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/LatLocGlob.lean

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
namespace PI.LatLocGlob
def loc {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (p : Ideal R) (L : Submodule R V) : Set V :=
  {x | ∃ s : R, s ∉ p ∧ s • x ∈ L}
def IsFullLat (K : Type) {R V : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V] (L : Submodule R V) : Prop :=
  L.FG ∧ Submodule.span K (L : Set V) = ⊤
def LatLocGlob : Prop :=
  ∀ (R K V : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module R V] [IsScalarTower R K V]
    (L0 : Submodule R V), IsFullLat K L0 →
    ∀ M : Ideal R → Set V,
      (∀ p : Ideal R, p.IsMaximal → ∃ N : Submodule R V, IsFullLat K N ∧ M p = loc p N) →
      Set.Finite {p : Ideal R | p.IsMaximal ∧ M p ≠ loc p L0} →
      ∃! L : Submodule R V, IsFullLat K L ∧ ∀ p : Ideal R, p.IsMaximal → loc p L = M p
end PI.LatLocGlob


