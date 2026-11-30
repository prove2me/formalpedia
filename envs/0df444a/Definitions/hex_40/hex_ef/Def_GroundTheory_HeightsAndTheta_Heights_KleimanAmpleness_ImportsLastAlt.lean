-- Prove2me | Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:55:30.393617+00:00
-- url     : https://prove2.me/theorems/40efe0be-ce41-50bd-9164-1fb73e5d5b72
-- title:
--   Imports Last Alt
-- statement:
--   Definitions and structural lemmas for Imports Last Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsLastAlt.lean

import Mathlib
import Definitions.hex_ac.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsModelWithBaseExOPnPt
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Theorems.hex_fd.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_hyps_fda0f093b273
import Theorems.hex_94.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_oneBlock_pnPt_d78a7602826c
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
def SpecialCurvesLift.Statement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra O Ω] [Algebra (FractionRing O) Ω] [IsScalarTower O (FractionRing O) Ω]
    (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)) (x : Fin (N + 1) → Ω),
    x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase O y k₀ →
      ∀ P : Ideal (NumbersDVR.MRing (fun _ : Unit => Fin (N + 1)) (IsLocalRing.ResidueField O)),
        NumbersDVR.IsMultiProjPrime P →
        NumbersDVR.specialIdeal (mIdealOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) ≤ P →
          ∃ W : Ideal (NumbersDVR.MRing ι (IsLocalRing.ResidueField O)), NumbersDVR.IsMultiProjPrime W ∧
            NumbersDVR.specialIdeal (mIdealOver O y) ≤ W ∧
            baseComap (IsLocalRing.ResidueField O) k₀ e W = P
theorem SpecialCurvesLift.hyps :
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase exO (IndefiniteRowSideFullHecke.Kleiman2.pnPt exF 1) () ∧
      NumbersDVR.IsMultiProjPrime (NumbersDVR.specialIdeal (mIdealOver exO (IndefiniteRowSideFullHecke.Kleiman2.oneBlock
        (IndefiniteRowSideFullHecke.Kleiman2.blockVec (IndefiniteRowSideFullHecke.Kleiman2.pnPt exF 1) () ∘ (Equiv.refl (Fin (1 + 1))).symm)))) := by
  refine ⟨SpecialCurves.hyps.1, ?_⟩
  rw [ModelCurvesLift.oneBlock_pnPt]
  exact SpecialCurves.hyps.2.1
example (h : SpecialCurvesLift.Statement) :=
  h exO Unit (IndefiniteRowSideFullHecke.Kleiman2.pnIdx 1) (IndefiniteRowSideFullHecke.Kleiman2.pnField exF 1) (IndefiniteRowSideFullHecke.Kleiman2.pnPt exF 1) () 1
    (Equiv.refl _) _ rfl SpecialCurvesLift.hyps.1 _ SpecialCurvesLift.hyps.2 le_rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


