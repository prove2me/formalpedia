-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.Gen.eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:36:08.538568+00:00
-- url     : https://prove2.me/submissions/c2e7b2d5-06e4-469c-acc0-11daba8f0eef

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_ac.hex_48.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_idem
import Theorems.hex_54.hex_a6.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cp_prod
import Theorems.hex_02.hex_fb.Thm_PositivityTheory_ThKG_Loc_Cone_Id_ext_cp
import Theorems.hex_98.hex_2b.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inf_prod
import Theorems.hex_8f.hex_a0.Thm_PositivityTheory_ThKG_Loc_Cone_Id_locChar_eq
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
theorem solution {P T : Finset (Pl F)} {𝔞 : FI E} {l : (AE F E)ˣ} (h : Gen P 𝔞 T l) {ν : Chr F E}
    (hν : UnrOff ν (P : Set (Pl F))) : Circle.toUnits (ν l) = idealVal ν 𝔞 := by
  classical
  let S := T.biUnion fun v => Formalism.L2.Host.aboveF (L := E) F v
  have hS : ∀ w, w ∈ S ↔ w.under (𝓞 F) ∈ T := fun w => by simp [S, mem_aboveF]
  have h1 : ∀ w ∉ S, cp F w l = 1 := fun w hw => by
    have := congrArg (cp F w) (h.off _ (mt (hS w).2 hw))
    rwa [cp_idem rfl, cp_idem rfl, map_one] at this
  have e : l = ∏ w ∈ S, locIdele F w (Units.map (cp F w).toMonoidHom l) :=
    Units.ext (ext_cp (h.inf.trans (inf_prod _ _).symm) fun w => by
      rw [cp_prod]; split_ifs with hw
      exacts [rfl, h1 w hw])
  have h2 : ∀ w ∉ S, count E w 𝔞 = 0 := fun w hw => by
    have := h.vl w
    rw [h1 w hw, map_one, ← exp_zero, exp_inj] at this
    omega
  rw [idealVal, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun w hw => by
    by_contra hn; exact hw (by simp [h2 w hn])]
  conv_lhs => rw [e]
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun w hw =>
    locChar_eq (hν w fun hP => h.dis _ ((hS w).1 hw) hP) _ (h.vl w)
