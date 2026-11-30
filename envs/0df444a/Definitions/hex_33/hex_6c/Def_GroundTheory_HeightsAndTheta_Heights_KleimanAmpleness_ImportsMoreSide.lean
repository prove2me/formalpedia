-- Prove2me | Definitions.hex_33.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreSide
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreSide
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:26:07.544794+00:00
-- url     : https://prove2.me/theorems/336cb11b-c20a-4c77-8bf1-26522a5ad67b
-- title:
--   Imports More Side
-- statement:
--   Definitions and structural lemmas for Imports More Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsMoreSide.lean

import Mathlib
import Definitions.hex_e0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefFibresSegreSt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
def ModelGenericPoint.Statement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K]
    [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (NumbersDVR.MRing ι O)) (d : ℕ),
    NumbersDVR.IsModelOver P d →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra O Ω) (_ : Algebra (FractionRing O) Ω)
      (_ : IsScalarTower O (FractionRing O) Ω) (y : (Σ k, ι k) → Ω),
      mIdealOver O y = P ∧ ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0
example (h : ModelGenericPoint.Statement) :=
  h exO Unit (fun _ => Fin 2) ⊥ 1 NefFibresSegre.hyps
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


