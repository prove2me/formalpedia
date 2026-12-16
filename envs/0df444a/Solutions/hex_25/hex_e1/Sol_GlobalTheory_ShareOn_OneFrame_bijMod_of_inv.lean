-- Prove2me | solution 1 for GlobalTheory.ShareOn.OneFrame.bijMod_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:16:42.117345+00:00
-- url     : https://prove2.me/submissions/bf2c73ef-91fa-4a56-adfd-1388ca1716de

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_63.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryTriangularPeriodsOfFramePointMove
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometry
import Definitions.hex_5f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotAntiIsometryOfTriangularRelatedPeriods
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriods
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Theorems.hex_f3.hex_02.Thm_GlobalTheory_ShareOn_OneFrame_map_mem_smul_top
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9c.hex_f4.Thm_Formalism_NG_IdemLiftAlt_map_mem_smul_top
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.OneFrame
variable {R : Type} [CommRing R] {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
namespace GlobalTheory.ShareOn.OneFrame
theorem _root_.solution {I : Ideal R} (f : M →ₗ[R] N) (g : N →ₗ[R] M) {m : R} (hm : m ∈ I)
    (h₁ : ∀ a, a = g (f a) + m • a) (h₂ : ∀ z, z = f (g z) + m • z) : BijMod I f := by
  refine ⟨fun a ha => ?_, fun z => ⟨g z, ?_⟩⟩
  · rw [h₁ a]
    exact Submodule.add_mem _ (map_mem_smul_top I g ha) (Submodule.smul_mem_smul hm Submodule.mem_top)
  · rw [sub_eq_iff_eq_add'.2 (h₂ z)]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
end GlobalTheory.ShareOn.OneFrame
