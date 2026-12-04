-- Prove2me | Definitions.hex_65.hex_44.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IwSemistable
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IwSemistable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:50:15.638067+00:00
-- url     : https://prove2.me/theorems/6544cf92-cbd3-50b5-8ed2-afe89281cc47
-- title:
--   Iw Semistable
-- statement:
--   Definitions and structural lemmas for Iw Semistable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/IwSemistable.lean

import Mathlib
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped NumberField
namespace GlobalTheory.IwLevel
def IwSemistable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (ϖ : R), Irreducible ϖ → ∀ (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ), 3 ≤ N → N.Coprime p →
    D.IsSimple → ∀ (i : Fin D.a) (w : Ideal (𝓞 D.F)), IsPlaceOf b i w →
    w.map (b.t i) = IsLocalRing.maximalIdeal R →
    Nonempty (HTIwRep b N w) ∧
      ∀ M : HTIwRep b N w, IsProper M.s ∧ GlobalTheory.Et.IsStrictlySemistable ϖ M.s
end GlobalTheory.IwLevel


