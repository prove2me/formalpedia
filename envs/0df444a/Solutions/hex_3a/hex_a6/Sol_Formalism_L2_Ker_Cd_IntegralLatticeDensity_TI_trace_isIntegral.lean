-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI.trace_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:58.970397+00:00
-- url     : https://prove2.me/submissions/3aa8b34c-4acb-4938-b811-7199f7de9049

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_87.hex_fe.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HfArith
import Definitions.hex_af.hex_92.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrdUnimod
import Definitions.hex_98.hex_ae.Def_Lemmata_PowMulVecEigenvalue_PowMulVecEig
import Definitions.hex_84.hex_a2.Def_Lemmata_GeneralBFactThirdBis_Imports
import Definitions.hex_92.hex_e4.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HermitianPairingIntegral
import Theorems.hex_06.hex_c3.Thm_Bl_DetNormLeProdRows_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_1c.hex_08.Thm_Bl_HermitianVanishing_goal1
import Theorems.hex_40.hex_06.Thm_Bl_NearbyExistence_goal1
import Theorems.hex_75.hex_11.Thm_Bl_PowMulVecEigenvalue_goal1
import Theorems.hex_f6.hex_0f.Thm_Bl_general_b_fact_left_form_goal1
import Theorems.hex_2a.hex_79.Thm_Bl_general_b_fact_left_last_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_de.hex_23.Thm_Bl_general_b_fact_second_last_goal1
import Theorems.hex_cd.hex_a6.Thm_Bl_general_b_fact_second_rest_goal1
import Theorems.hex_95.hex_6f.Thm_Bl_general_b_fact_third_bis_goal1
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_a5.hex_3e.Thm_P2M_Bl_general_b_fact_second_________goal1_6bfa6f8fec37
import Theorems.hex_27.hex_1d.Thm_P2M_Bl_general_b_fact_second_______goal1_d3261d09d138
import Theorems.hex_15.hex_df.Thm_P2M_Bl_general_b_fact_second______goal1_b283150bff17


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open Polynomial NumberField Matrix
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI
theorem _root_.solution {E : Type*} [Field E] [NumberField E] (φ : E →+* ℂ) {n : ℕ}
    (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (M : Matrix (Fin n) (Fin n) E) (hM : ∀ x ∈ L, M *ᵥ x ∈ L) : IsIntegral ℤ M.trace := by
  first | exact Bl.general_b_fact_third_bis.goal1 .. | (apply Bl.general_b_fact_third_bis.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_third_bis.goal1 <;> assumption) | (apply @Bl.general_b_fact_third_bis.goal1 <;> assumption) | (intros; apply @Bl.general_b_fact_third_bis.goal1 <;> assumption) | (apply @Bl.general_b_fact_third_bis.goal1 <;> first | assumption | infer_instance) | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› φ n L hfg hsp M hM | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› φ n L hfg hsp M | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› φ n L hfg hsp | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› φ n L hfg | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› φ n L | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› φ n | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› φ | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› ‹_› | exact @Bl.general_b_fact_third_bis.goal1 E ‹_› | exact @Bl.general_b_fact_third_bis.goal1 E
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI
