-- Prove2me | solution 1 for GlobalTheory.Mem.WeilTransport.weilCoreEx_of_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:00.918139+00:00
-- url     : https://prove2.me/submissions/7ffee26c-6f9b-443c-a882-4013307d4fc1

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumEqTraceOriented
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord
import Theorems.hex_cd.hex_4b.Thm_GlobalTheory_Mem_WeilTransport_exists_isWeilOn_of_coord
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_Mem_WeilTransport_isCoord_large
import Theorems.hex_30.hex_84.Thm_GlobalTheory_Mem_WeilTransport_isCoord_small
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4a.hex_47.Thm_Formalism_L2_Theta_actHom_swap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4d.hex_11.Thm_GlobalTheory_OrientedSmall_bridgeSmall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Mem.WeilTransport
theorem _root_.solution : ∀ D : D7, (∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (χS χT : IdC D), IsHeckeChar D χS → IsHeckeChar D χT → ResEta D χS S.rank → ResEta D χT T.rank → ∃ om, Formalism.IndefR.Datum.IsWeilDatumO ψ S T χS χT om) → WeilCoreEx D := by
  intro D hO ψ hψ
  have key : ∀ (V W : HSp D) (χ χ' : IdC D), ∃ om, admitted V W χ χ' → IsWeilOn ψ V W χ χ' om := by
    intro V W χ χ'
    by_cases ha : admitted V W χ χ'
    swap
    · exact ⟨1, fun h => absurd h ha⟩
    obtain ⟨hne, h1, h2, h3, h4⟩ := ha
    suffices h : ∃ om, IsWeilOn ψ V W χ χ' om from h.imp fun _ h _ => h
    rcases lt_or_gt_of_ne hne with hr | hr
    · obtain ⟨om, H⟩ := hO ψ hψ V W χ χ' h1.1 h2.1 h3 h4
      refine exists_isWeilOn_of_coord (isCoord_small V W hr) H (MonoidHom.id _) continuous_id
        (fun g h x => (GlobalTheory.OrientedSmall.bridgeSmall D V W hr.le).2 g h x) (fun _ a _ b => ⟨a, b⟩)
        fun e g h hg hh x y hx hy => ⟨x, y, hg, hh, hx, hy, ?_⟩
      unfold splitFacO splitFac
      rw [if_pos hr.le]
    · obtain ⟨om, H⟩ := hO ψ hψ W V χ' χ h2.1 h1.1 h4 h3
      refine exists_isWeilOn_of_coord (isCoord_large W V hr) H ((MonoidHom.snd _ _).prod (MonoidHom.fst _ _)) continuous_swap
        (fun g h x => ?_) (fun _ a _ b => ⟨b, a⟩) fun e g h hg hh x y hx hy => ⟨y, x, hh, hg, hy, hx, ?_⟩
      · have e1 := (GlobalTheory.OrientedSmall.bridgeSmall D W V hr.le).2 h g x
        have e2 := actHom_swap V W hne g h (mulGramInv W V x)
        exact Matrix.transpose_injective (e1.trans e2)
      · unfold splitFacO splitFac
        rw [if_neg (not_le.2 hr), mul_comm]
  choose om hom using key
  exact ⟨⟨om, hom⟩⟩
end GlobalTheory.Mem.WeilTransport
