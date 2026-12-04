-- Prove2me | solution 1 for CompanionTheory.D.Upq.BesselFunctionalConstruction.atFormAdm_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:06:44.373781+00:00
-- url     : https://prove2.me/submissions/dc7ce067-3690-4a8f-b7b3-afce07da6143

import Definitions.hex_16.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TorusMovesCharacter
import Definitions.hex_76.hex_e8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_DDFormC
import Definitions.hex_17.hex_1c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_AtFormC
import Definitions.hex_34.hex_9e.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_AtFormAdmC
import Definitions.hex_35.hex_cf.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_JacquetFunctionalNormalization
import Definitions.hex_6d.hex_35.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_ModExists
import Definitions.hex_9a.hex_a8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_FinalC
import Theorems.hex_e6.hex_88.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_shapeC
import Theorems.hex_e3.hex_71.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_beBessel
import Theorems.hex_c8.hex_75.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_beConv
import Theorems.hex_89.hex_61.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_inputs_holds
import Theorems.hex_e4.hex_99.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_kFinForm
import Theorems.hex_3c.hex_a9.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_normIdSm
import Theorems.hex_3f.hex_ba.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_zeroCase
import Theorems.hex_68.hex_8e.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_zeroCaseDD
import Theorems.hex_11.hex_94.Thm_Formalism_FourierDecayAlt_P_UnipotentHaarMeasurability_GC_smooth_admissible_form_one_side
import Theorems.hex_47.hex_e4.Thm_Formalism_FourierDecayAlt_P_UnipotentHaarMeasurability_G_smooth_admissible_form_one_side
import Theorems.hex_de.hex_9d.Thm_Formalism_FourierDecayAlt_P_UnipotentHaarMeasurability_smooth_admissible_form_one_side
import Theorems.hex_a3.hex_c2.Thm_Formalism_FourierDecayAlt_P_schur_hermitian
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.BesselFunctionalConstruction
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.S3dx6
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {h : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx k r → (H →L[ℂ] H)} {w0 : H} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [CompleteSpace Wp] [FiniteDimensional ℂ Wp] {z : Fin (2 * r + k + 1) → ℂ} {c : ℂ} {u : Fin k → ℝ}
  {π : Mx k r → (Wp →L[ℂ] Wp)} {μW μN μG νq : Measure (Mt k r)}
namespace CompanionTheory.D.Upq.BesselFunctionalConstruction
theorem _root_.solution (hS : Side k r ε lam h σ w0 z c u π μW μN μG νq) :
    AtFormAdm z c π μW μN μG νq σ w0 :=
  UnipotentHaarMeasurability.GC.smooth_admissible_form_one_side schur_hermitian beConv normIdSm beBessel shapeC kFinForm
    zeroCase zeroCaseDD inputs_holds k r ε lam h H σ w0 Wp z c u π μW μN μG νq hS
end CompanionTheory.D.Upq.BesselFunctionalConstruction
