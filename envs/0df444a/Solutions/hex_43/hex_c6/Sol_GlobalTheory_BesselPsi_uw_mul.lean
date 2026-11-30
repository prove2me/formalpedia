-- Prove2me | solution 1 for GlobalTheory.BesselPsi.uw_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:53:08.959062+00:00
-- url     : https://prove2.me/submissions/f1227d26-6994-4444-b075-c7d9ce0524e9

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_9c.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnipotentEquivHolds
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Theorems.hex_59.hex_88.Thm_GlobalTheory_BesselPsi_hpk_unit
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.BesselPsi
open Formalism.QuantumDeterminants
namespace GlobalTheory.BesselPsi
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
    {g g' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : g ∈ UWset k r z) (hg' : g' ∈ UWset k r z) : g * g' ∈ UWset k r z := by
  refine ⟨(uHGroup _ _ (hpk_unit k r)).2.1 g hg.1 g' hg'.1, fun a => ⟨?_, ?_⟩, ?_⟩
  · rw [← Matrix.mulVec_mulVec, (hg'.2.1 a).1, (hg.2.1 a).1]
  · rw [← Matrix.mulVec_mulVec, (hg'.2.1 a).2, (hg.2.1 a).2]
  · rw [← Matrix.mulVec_mulVec, hg'.2.2, hg.2.2]
end GlobalTheory.BesselPsi
