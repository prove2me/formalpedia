-- Prove2me | solution 1 for CompanionTheory.D.Upq.BesselFunctionalConstruction.dDForm_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:07:05.615725+00:00
-- url     : https://prove2.me/submissions/f3dfbfc2-65d6-4593-bc74-15b318da38f0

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
import Theorems.hex_fd.hex_a2.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_decDD
import Theorems.hex_89.hex_61.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_inputs_holds
import Theorems.hex_3c.hex_a9.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_normIdSm
import Theorems.hex_7a.hex_04.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_GC_discrete_form_one_side
import Theorems.hex_14.hex_5d.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_G_discrete_form_one_side
import Theorems.hex_a6.hex_1b.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_discrete_form_one_side
import Theorems.hex_e8.hex_b0.Thm_Formalism_FourierDecayAlt_P_growth_group_bound
import Theorems.hex_ba.hex_b2.Thm_Formalism_FourierDecayAlt_P_growth_spherical_bound
import Theorems.hex_30.hex_f0.Thm_Formalism_FourierDecayAlt_P_norm_inverse_bound
import Theorems.hex_2b.hex_78.Thm_Formalism_FourierDecayAlt_P_psi_constant
import Theorems.hex_a3.hex_c2.Thm_Formalism_FourierDecayAlt_P_schur_hermitian
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_29.hex_d9.Thm_Formalism_MainNotions_InverseNormDecayBounds_decDD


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
    DDForm z c π μW μN μG νq σ w0 :=
  DDSmoothness.GC.discrete_form_one_side psi_constant schur_hermitian norm_inverse_bound
    growth_spherical_bound growth_group_bound decDD beConv normIdSm beBessel shapeC inputs_holds
    k r ε lam h H σ w0 Wp z c u π μW μN μG νq hS
end CompanionTheory.D.Upq.BesselFunctionalConstruction
