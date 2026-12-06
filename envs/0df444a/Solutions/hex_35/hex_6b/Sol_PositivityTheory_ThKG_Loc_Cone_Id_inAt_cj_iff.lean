-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.inAt_cj_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:52.140061+00:00
-- url     : https://prove2.me/submissions/618321b6-6e87-4c8c-a4c1-b83b703c0f93

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_b6.hex_4f.Thm_PositivityTheory_ThK_Vac_cA_cA
import Theorems.hex_5b.hex_22.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cj_cj
import Theorems.hex_b9.hex_bf.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cj_ne
import Theorems.hex_ac.hex_07.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inAt_cj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (hσ : ∀ x, σ (σ x) = x)
theorem solution {𝔞 : FI E} (h0 : 𝔞 ≠ 0) {v : Pl F} {x : AE F E} : InAt 𝔞 v (cA σ x) ↔ InAt (cj hσ 𝔞) v x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := inAt_cj hσ h0 h
    rwa [PositivityTheory.ThK.Vac.cA_cA hσ] at this
  · have := inAt_cj hσ (cj_ne hσ h0) h
    rwa [cj_cj] at this
