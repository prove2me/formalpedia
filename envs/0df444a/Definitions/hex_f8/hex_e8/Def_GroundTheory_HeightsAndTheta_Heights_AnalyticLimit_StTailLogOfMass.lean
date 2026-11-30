-- Prove2me | Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:00.083175+00:00
-- url     : https://prove2.me/theorems/f8e8d286-f2b3-5ce8-a9ff-424ce545e6d1
-- title:
--   St Tail Log Of Mass
-- statement:
--   Definitions and structural lemmas for St Tail Log Of Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StTailLogOfMass.lean

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_46.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergySum
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_e6.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailShift
import Theorems.hex_5d.hex_c7.Thm_ReciprocityTheory_AnForm_M_PLC_locDens_congr_phi
import Theorems.hex_6f.hex_95.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_congr_phi
import Theorems.hex_30.hex_7a.Thm_ReciprocityTheory_AnForm_M_projLine_isPlurisubharmonic
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential
import Theorems.hex_56.hex_86.Thm_ReciprocityTheory_AnForm_M_projectiveLine_fubiniStudy_mass_one
import Theorems.hex_c1.hex_b3.Thm_ReciprocityTheory_AnForm_fsDens_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens)
noncomputable section
def shellConst (D : ℕ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ (D + 1) / 2 ^ k
def TailLogOfMass.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (Yo : Set X) (r : X → ℝ) (th : LocPot X) (u : Fin D → X → ℝ), IsOpen Yo → ContinuousOn r Yo →
    (∀ x ∈ Yo, Real.exp 1 ≤ r x) → IsPotential A th → (∀ i, A.SmoothOn Yo (u i)) →
    (∀ i, FormNonneg A Yo (potForm th (u i))) → ∀ CE : ℝ,
    TailMassBound A Yo r (fun i => potForm th (u i)) CE →
    TailLogBound A Yo r (fun i => potForm th (u i)) (shellConst D * CE)
section Inhabitants
open ReciprocityTheory.AnForm (fsDens fsDens_pos levi)
open ReciprocityTheory.AnForm.M (p1 fsPot projLine_isSmoothPotential projLine_isPlurisubharmonic projectiveLine_fubiniStudy_mass_one)
open ReciprocityTheory.AnForm.M.PLC (locDens_congr_phi mInt_congr_phi)
end Inhabitants
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


