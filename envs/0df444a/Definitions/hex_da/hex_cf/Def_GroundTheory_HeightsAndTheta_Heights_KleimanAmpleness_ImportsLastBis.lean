-- Prove2me | Definitions.hex_da.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastBis
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastBis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:24.204996+00:00
-- url     : https://prove2.me/theorems/dacf42d7-8729-5896-a33d-f41e1e2f2353
-- title:
--   Imports Last Bis
-- statement:
--   Definitions and structural lemmas for Imports Last Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsLastBis.lean

import Mathlib
import Definitions.hex_ac.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsModelWithBaseExOPnPt
import Theorems.hex_7c.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurves_hyps_e15dd6bc43ab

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
def SpecialModelPoint.Statement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω]
    [Algebra (FractionRing O) Ω] [IsScalarTower O (FractionRing O) Ω]
    (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (y : (Σ k, ι k) → Ω) (k₀ : K), IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase O y k₀ →
    ∀ (Ω' : Type) [Field Ω'] [Algebra (IsLocalRing.ResidueField O) Ω'] (y' : (Σ k, ι k) → Ω'),
      (∀ k, ∃ i, y' ⟨k, i⟩ ≠ 0) →
      NumbersDVR.specialIdeal (mIdealOver O y) ≤ mIdealOver (IsLocalRing.ResidueField O) y' →
      IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase (IsLocalRing.ResidueField O) y' k₀
theorem SpecialModelPoint.hyps :
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase exO (IndefiniteRowSideFullHecke.Kleiman2.pnPt exF 1) () ∧
      (∀ k, ∃ i, IndefiniteRowSideFullHecke.Kleiman2.pnPt (IsLocalRing.ResidueField exO) 1 ⟨k, i⟩ ≠ 0) ∧
      NumbersDVR.specialIdeal (mIdealOver exO (IndefiniteRowSideFullHecke.Kleiman2.pnPt exF 1)) ≤
        mIdealOver (IsLocalRing.ResidueField exO) (IndefiniteRowSideFullHecke.Kleiman2.pnPt (IsLocalRing.ResidueField exO) 1) := by
  refine ⟨isModelWithBase_exO_pnPt, fun _ => ⟨0, IndefiniteRowSideFullHecke.Kleiman2.pnPt_ne_zero _ 1 _⟩, ?_⟩
  rw [specialIdeal_exO_pnPt]
  exact bot_le
example (h : SpecialModelPoint.Statement) :=
  h exO (IndefiniteRowSideFullHecke.Kleiman2.pnField exF 1) Unit (IndefiniteRowSideFullHecke.Kleiman2.pnIdx 1) (IndefiniteRowSideFullHecke.Kleiman2.pnPt exF 1) ()
    SpecialModelPoint.hyps.1 _ (IndefiniteRowSideFullHecke.Kleiman2.pnPt (IsLocalRing.ResidueField exO) 1) SpecialModelPoint.hyps.2.1
    SpecialModelPoint.hyps.2.2
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


