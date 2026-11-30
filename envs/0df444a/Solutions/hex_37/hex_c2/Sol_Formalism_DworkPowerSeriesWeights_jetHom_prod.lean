-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.jetHom_prod
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:01:34.741015+00:00
-- url     : https://prove2.me/submissions/6c61d468-f3a0-40f5-8f7c-370e8006cdaf

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_47.hex_1d.Def_Formalism_GaussJetBounds_StatementE
import Definitions.hex_ba.hex_d3.Def_Formalism_GaussJetBounds_GaussJetProofs_SubstitutionWeightBound
import Definitions.hex_3c.hex_57.Def_Formalism_GaussJetBounds_GaussJetProofs_PureCrossTermWeight
import Definitions.hex_ed.hex_05.Def_Formalism_GaussJetBounds_GaussJetProofs_AsmRDotAddRight
import Definitions.hex_d9.hex_b4.Def_Formalism_GaussJetBounds_GaussJetProofs_OneLetterRadiusIdentity
import Definitions.hex_73.hex_8a.Def_Formalism_IncomingBounds_WeightIdentities
import Definitions.hex_bf.hex_33.Def_Formalism_GaussJetBounds_OneLetterRadius
import Definitions.hex_2d.hex_4d.Def_Formalism_GaussJetBounds_GaussJetProofs_FrameCoeffMulLin
import Definitions.hex_76.hex_15.Def_Formalism_GaussJetBounds_GaussJetProofs_CapacityLeReachCapacity
import Definitions.hex_91.hex_aa.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAJet
import Theorems.hex_2e.hex_23.Thm_Formalism_DworkPowerSeriesWeights_jetHom_one
import Theorems.hex_69.hex_b5.Thm_Formalism_DworkPowerSeriesWeights_jetHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
variable {K : Type u} [NormedField K] {ι σ : Type*} (lt : ι → σ)
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution {α : Type*} (s : Finset α) (n : α → σ →₀ ℕ) (F : α → MvPowerSeries ι K)
    (h : ∀ a ∈ s, jetHom lt (n a) (F a)) : jetHom lt (∑ a ∈ s, n a) (∏ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jetHom_one (K := K) lt
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact jetHom_mul lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Formalism.DworkPowerSeriesWeights
