-- Prove2me | solution 1 for P2M_Formalism_L2_G_Model_finrank_tensor__af845b7a8643
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:04:12.49156+00:00
-- url     : https://prove2.me/submissions/56325c7c-2e69-4697-9fdc-ef8748847a9a

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.L2.G.Model
theorem _root_.solution (Kf : Type) [Field Kf] (S : Type) [Fintype S] [DecidableEq S] (k n : ℕ)
    (ν : S → Fin n → ℕ) :
    Module.finrank Kf (tensorLat Kf Kf fun s => dualWeyl Kf k n (ν s)) =
      ∏ s, Module.finrank Kf (dualWeyl Kf k n (ν s)) := by
  choose b hb using fun s => Formalism.GradedWeylDivisibility.sSBasis Kf k n (ν s)
  haveI : ∀ s, Fintype ↥(ssIdx k n (ν s)) := fun s => (Formalism.GradedWeylDivisibility.sSIdxFinite k n (ν s)).fintype
  obtain ⟨hli, hsp⟩ := Formalism.GradedWeylDivisibility.tensorBasis Kf Kf S k n (fun s => ↥(ssIdx k n (ν s)))
    (fun s => dualWeyl Kf k n (ν s)) b (fun s => (hb s).1.1) (fun s => (hb s).1.2.1)
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_pi]
  refine Finset.prod_congr rfl (fun s _ => ?_)
  rw [← (hb s).1.2.1, finrank_span_eq_card (hb s).1.1]
end Formalism.L2.G.Model
