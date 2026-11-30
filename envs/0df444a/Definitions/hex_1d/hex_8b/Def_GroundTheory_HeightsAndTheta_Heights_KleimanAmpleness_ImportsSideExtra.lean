-- Prove2me | Definitions.hex_1d.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideExtra
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:03.215131+00:00
-- url     : https://prove2.me/theorems/1d8b7ddf-441e-5021-9d41-2c9a3cedfe3e
-- title:
--   Imports Side Extra
-- statement:
--   Definitions and structural lemmas for Imports Side Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsSideExtra.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver)
def SectionsPoly.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ →
      ∃ P : MvPolynomial K ℚ, FieldNumbers.EventuallyPoly (NumbersDVR.hilbFn (mIdealOver F y)) P ∧
        ∀ β : K → ℤ, ∀ᶠ c : ℕ in Filter.atTop,
          (Module.finrank F (secOver F y (β + (c : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)) : ℚ) =
            eval (fun k => (((β + (c : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k : ℤ) : ℚ)) P
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


