-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Iwa.stab_latW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:11:36.857406+00:00
-- url     : https://prove2.me/submissions/40c7b451-fb71-49fe-a892-16e27bea2ad4

import Definitions.hex_b0.hex_8d.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLineStab
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLatWIff
import Theorems.hex_2e.hex_5c.Thm_P2M_PositivityTheory_ThKG_Loc_Iwa_mem_latW_iff__bd36bed2e709
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_b4.Thm_GlobalTheory_SplitPlace_map_mulVec
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0e.hex_4b.Thm_PositivityTheory_ThKH_Iwas_at_mulVec_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
namespace PositivityTheory.ThKG.Loc.Iwa
theorem _root_.solution {Y : Spc F E n} {k : UA σ Y.J} (hk : k ∈ UAt σ Y (evFin F v)) {κ : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)}
    (e : (mat k).map (compFin F E v) = κ) (h : ∀ z ∈ latLoc F Y.L v, κ *ᵥ z ∈ latLoc F Y.L v) :
    ∀ y ∈ latW Y v, mat k *ᵥ y ∈ latW Y v := fun y hy => by
  obtain ⟨h1, h2⟩ := (mem_latW_iff' Y y).1 hy
  refine (mem_latW_iff' Y _).2 ⟨at_mulVec_right _ h1, ?_⟩
  convert h _ h2 using 1
  funext i
  rw [← e]
  exact RingHom.map_mulVec (compFin F E v) _ y i
end PositivityTheory.ThKG.Loc.Iwa
