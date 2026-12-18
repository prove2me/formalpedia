-- Prove2me | solution 1 for Ad3.R.rs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:11:09.528901+00:00
-- url     : https://prove2.me/submissions/dd6ca865-e2fa-4898-a939-1cc803a3c29d

import Definitions.hex_b6.hex_b6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_RsAsm
import Definitions.hex_e0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirstStatement
import Definitions.hex_f0.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecondStatement
import Definitions.hex_b5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourthStatement
import Definitions.hex_08.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourthStatement
import Definitions.hex_00.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecondStatement
import Definitions.hex_f4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSixthOfEarlierStatement
import Definitions.hex_00.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecondStatement
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariableStatement
import Definitions.hex_2e.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaFactorStatement
import Definitions.hex_a7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquationStatement
import Definitions.hex_bf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuationStatement
import Definitions.hex_01.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishingStatement
import Definitions.hex_3d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecompositionStatement
import Definitions.hex_d7.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentativesStatement
import Definitions.hex_04.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformHeckeEigenvalueStatement
import Definitions.hex_b0.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishingStatement
import Definitions.hex_85.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneStatement
import Definitions.hex_f3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramifiedStatement
import Definitions.hex_ba.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactorStatement
import Definitions.hex_e0.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerNewformStatement
import Definitions.hex_1a.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFactsStatement
import Definitions.hex_c7.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainDescriptionStatement
import Definitions.hex_d4.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescriptionStatement
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvarianceStatement
import Definitions.hex_c3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterIntegralPropertiesStatement
import Definitions.hex_b9.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbitsStatement
import Definitions.hex_d2.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatementStatement
import Definitions.hex_33.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRowStatement
import Definitions.hex_63.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergenceStatement
import Definitions.hex_1a.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfoldingStatement
import Definitions.hex_6f.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergenceStatement
import Definitions.hex_06.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralConvergenceStatement
import Definitions.hex_60.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfoldedStatement
import Definitions.hex_f2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirstStatement
import Definitions.hex_cc.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecondStatement
import Definitions.hex_8a.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThirdStatement
import Definitions.hex_48.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianSchwartzBruhatStatement
import Definitions.hex_be.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussianStatement
import Definitions.hex_b1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanLocalIntegralStatement
import Definitions.hex_06.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1Statement
import Definitions.hex_dd.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftExistenceStatement
import Definitions.hex_01.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductorStatement
import Definitions.hex_73.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelStatement
import Definitions.hex_05.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevelCharacterStatement
import Definitions.hex_3a.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalTypeStatement
import Definitions.hex_c0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvaluesStatement
import Definitions.hex_7c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansionStatement
import Definitions.hex_fe.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecayStatement
import Definitions.hex_00.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficientsStatement
import Definitions.hex_55.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidalityStatement
import Definitions.hex_88.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspFormStatement
import Definitions.hex_56.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittakerStatement
import Definitions.hex_dc.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinEulerProductStatement
import Definitions.hex_50.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartialStatement
import Definitions.hex_65.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductStatement
import Definitions.hex_e3.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenformStatement
import Definitions.hex_2e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGlobalIdentityStatement
import Definitions.hex_9b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBoundStatement
import Definitions.hex_8b.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergArchimedeanFactorStatement
import Definitions.hex_e9.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalyticStatement
import Definitions.hex_b0.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergTheoremStatement
import Definitions.hex_c9.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_RsOf
import Theorems.hex_3e.hex_44.Thm_Ad3_R_rs_asm
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_c6.hex_c3.Thm_GlobalTheory_CompanionTheory_RealArchimedeanCharacter_E5
import Theorems.hex_4c.hex_53.Thm_GlobalTheory_T_archimedean_local_integral
import Theorems.hex_ec.hex_9b.Thm_GlobalTheory_T_central_character_integral_properties
import Theorems.hex_da.hex_85.Thm_GlobalTheory_T_congruence_subgroup_coset_decomposition
import Theorems.hex_c9.hex_45.Thm_GlobalTheory_T_eisenstein_basic_first
import Theorems.hex_05.hex_c3.Thm_GlobalTheory_T_eisenstein_basic_second
import Theorems.hex_d9.hex_17.Thm_GlobalTheory_T_eisenstein_basic_third
import Theorems.hex_4c.hex_d6.Thm_GlobalTheory_T_eisenstein_euler_product
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_T_epstein_series_absolute_convergence
import Theorems.hex_77.hex_df.Thm_GlobalTheory_T_fundamental_domain_description
import Theorems.hex_e8.hex_0d.Thm_GlobalTheory_T_fundamental_domain_integral_central_invariance
import Theorems.hex_5e.hex_97.Thm_GlobalTheory_T_fundamental_domain_invariance_of_description
import Theorems.hex_da.hex_ac.Thm_GlobalTheory_T_gaussian_schwartz_bruhat
import Theorems.hex_e7.hex_31.Thm_GlobalTheory_T_global_functional_equation_h1
import Theorems.hex_92.hex_8b.Thm_GlobalTheory_T_global_rankin_selberg_basic_facts
import Theorems.hex_8b.hex_82.Thm_GlobalTheory_T_global_zeta_integral_convergence
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_T_global_zeta_integral_unfolded
import Theorems.hex_7d.hex_f4.Thm_GlobalTheory_T_hecke_coset_representatives
import Theorems.hex_5a.hex_b0.Thm_GlobalTheory_T_hecke_projection_eigenform
import Theorems.hex_49.hex_b0.Thm_GlobalTheory_T_kernel_functional_equation_of_two_variable
import Theorems.hex_d0.hex_d7.Thm_GlobalTheory_T_newform_hecke_eigenvalue
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_T_newform_lift_conductor
import Theorems.hex_47.hex_bb.Thm_GlobalTheory_T_newform_lift_cusp_form
import Theorems.hex_f8.hex_a5.Thm_GlobalTheory_T_newform_lift_cuspidality
import Theorems.hex_fe.hex_59.Thm_GlobalTheory_T_newform_lift_existence
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_T_newform_lift_fourier_coefficients
import Theorems.hex_c1.hex_ce.Thm_GlobalTheory_T_newform_lift_hecke_eigenvalues
import Theorems.hex_12.hex_c9.Thm_GlobalTheory_T_newform_lift_level
import Theorems.hex_f2.hex_e2.Thm_GlobalTheory_T_newform_lift_level_character
import Theorems.hex_0c.hex_63.Thm_GlobalTheory_T_newform_lift_local_type
import Theorems.hex_42.hex_82.Thm_GlobalTheory_T_newform_lift_local_whittaker
import Theorems.hex_1c.hex_fb.Thm_GlobalTheory_T_newform_lift_rapid_decay
import Theorems.hex_2f.hex_24.Thm_GlobalTheory_T_newform_lift_whittaker_expansion
import Theorems.hex_d3.hex_1f.Thm_GlobalTheory_T_newform_multiplicity_one
import Theorems.hex_5f.hex_f2.Thm_GlobalTheory_T_newform_multiplicity_one_unramified
import Theorems.hex_41.hex_31.Thm_GlobalTheory_T_newform_torus_vanishing
import Theorems.hex_71.hex_a7.Thm_GlobalTheory_T_rankin_selberg_archimedean_factor
import Theorems.hex_a8.hex_1b.Thm_GlobalTheory_T_rankin_selberg_euler_product
import Theorems.hex_14.hex_ef.Thm_GlobalTheory_T_rankin_selberg_euler_product_partial
import Theorems.hex_cd.hex_18.Thm_GlobalTheory_T_rankin_selberg_fifth_of_second
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_T_rankin_selberg_functional_equation
import Theorems.hex_ea.hex_4c.Thm_GlobalTheory_T_rankin_selberg_gamma_bound
import Theorems.hex_27.hex_04.Thm_GlobalTheory_T_rankin_selberg_gamma_factor
import Theorems.hex_af.hex_88.Thm_GlobalTheory_T_rankin_selberg_global_identity
import Theorems.hex_d8.hex_19.Thm_GlobalTheory_T_rankin_selberg_l_function_analytic
import Theorems.hex_fd.hex_3b.Thm_GlobalTheory_T_rankin_selberg_local_first
import Theorems.hex_90.hex_e2.Thm_GlobalTheory_T_rankin_selberg_local_fourth
import Theorems.hex_38.hex_32.Thm_GlobalTheory_T_rankin_selberg_local_nonvanishing
import Theorems.hex_35.hex_2f.Thm_GlobalTheory_T_rankin_selberg_local_second
import Theorems.hex_11.hex_fb.Thm_GlobalTheory_T_rankin_selberg_meromorphic_continuation
import Theorems.hex_5b.hex_cb.Thm_GlobalTheory_T_rankin_selberg_seventh_of_second
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_T_rankin_selberg_sixth_of_earlier
import Theorems.hex_1e.hex_ab.Thm_GlobalTheory_T_rankin_selberg_theorem
import Theorems.hex_bb.hex_7c.Thm_GlobalTheory_T_rankin_selberg_third_of_second_fourth
import Theorems.hex_51.hex_c8.Thm_GlobalTheory_T_rankin_selberg_unfolding
import Theorems.hex_64.hex_1a.Thm_GlobalTheory_T_symplectic_fourier_gaussian
import Theorems.hex_35.hex_e5.Thm_GlobalTheory_T_unfolding_bottom_row_orbits
import Theorems.hex_52.hex_96.Thm_GlobalTheory_T_unfolding_integral_bottom_row
import Theorems.hex_59.hex_a8.Thm_GlobalTheory_T_unfolding_mirabolic_cosets_statement
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_T_unramified_rankin_selberg_local_factor
import Theorems.hex_b6.hex_5e.Thm_GlobalTheory_T_unramified_whittaker_newform
import Theorems.hex_f9.hex_32.Thm_GlobalTheory_T_zeta_integral_absolute_convergence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.R
namespace Ad3.R
theorem _root_.solution : Ad3.Loc2 → Ad3.RS :=
  rs_asm
    (@GlobalTheory.T.rankin_selberg_local_first : Ad3.R.A1)
    (@GlobalTheory.T.rankin_selberg_local_second : Ad3.R.A2)
    (@GlobalTheory.T.rankin_selberg_local_fourth : Ad3.R.A4)
    (@GlobalTheory.T.rankin_selberg_third_of_second_fourth : Ad3.R.A2 → Ad3.R.A4 → Ad3.R.A3)
    (@GlobalTheory.T.rankin_selberg_fifth_of_second : Ad3.R.A2 → Ad3.R.A5)
    (@GlobalTheory.T.rankin_selberg_sixth_of_earlier : Ad3.R.A1 → Ad3.R.A3 → Ad3.R.A4 → Ad3.R.A5 → Ad3.R.A6)
    (@GlobalTheory.T.rankin_selberg_seventh_of_second : Ad3.R.A2 → Ad3.R.A7)
    (@GlobalTheory.T.kernel_functional_equation_of_two_variable : Ad3.R.A7 → Ad3.R.A8)
    (@GlobalTheory.T.rankin_selberg_gamma_factor : Ad3.R.LocalGammaFunctionalEquation)
    (@GlobalTheory.T.rankin_selberg_functional_equation : Ad3.R.A1 → Ad3.R.A6 → Ad3.R.A8 → Ad3.R.LocalGammaFunctionalEquation → Ad3.R.A9)
    (@GlobalTheory.T.rankin_selberg_meromorphic_continuation : Ad3.Loc2 → Ad3.R.A10)
    (@GlobalTheory.T.rankin_selberg_local_nonvanishing : Ad3.Loc2 → Ad3.R.A10 → Ad3.R.A11)
    (@GlobalTheory.T.congruence_subgroup_coset_decomposition : Ad3.R.C1)
    (@GlobalTheory.T.hecke_coset_representatives : Ad3.R.C0)
    (@GlobalTheory.T.newform_hecke_eigenvalue : Ad3.R.C1 → Ad3.R.U1)
    (@GlobalTheory.T.newform_torus_vanishing : Ad3.R.C1 → Ad3.R.U0)
    (@GlobalTheory.T.newform_multiplicity_one : Ad3.R.A2 → Ad3.R.C1 → Ad3.R.M1)
    (@GlobalTheory.T.newform_multiplicity_one_unramified : Ad3.R.A2 → Ad3.R.C1 → Ad3.R.M0)
    (@GlobalTheory.T.unramified_rankin_selberg_local_factor : Ad3.Loc2 → Ad3.R.E4)
    (@GlobalTheory.T.unramified_whittaker_newform : Ad3.R.U2)
    (@GlobalTheory.T.global_rankin_selberg_basic_facts : Ad3.R.B0)
    (@GlobalTheory.T.fundamental_domain_description : Ad3.R.D0)
    (@GlobalTheory.T.fundamental_domain_invariance_of_description : Ad3.R.D0 → Ad3.R.G0)
    (@GlobalTheory.T.fundamental_domain_integral_central_invariance : Ad3.R.G1a)
    (@GlobalTheory.T.central_character_integral_properties : Ad3.R.G1a → Ad3.R.G1)
    (@GlobalTheory.T.unfolding_bottom_row_orbits : Ad3.R.G2a)
    (@GlobalTheory.T.unfolding_mirabolic_cosets_statement : Ad3.R.G2b)
    (@GlobalTheory.T.unfolding_integral_bottom_row : Ad3.R.G2b → Ad3.R.G2c)
    (@GlobalTheory.T.epstein_series_absolute_convergence : Ad3.R.G3a)
    (@GlobalTheory.T.rankin_selberg_unfolding : Ad3.R.G2a → Ad3.R.G2b → Ad3.R.G3a → Ad3.R.G3)
    (@GlobalTheory.T.zeta_integral_absolute_convergence : Ad3.R.AdelicThetaPoissonSummation)
    (@GlobalTheory.T.global_zeta_integral_convergence : Ad3.R.G1a → Ad3.R.G3 → Ad3.R.AdelicThetaPoissonSummation → Ad3.R.G4)
    (@GlobalTheory.T.global_zeta_integral_unfolded : Ad3.R.G2c → Ad3.R.G3 → Ad3.R.G3a → Ad3.R.G5)
    (@GlobalTheory.T.eisenstein_basic_first : Ad3.R.B0 → Ad3.R.E1)
    (@GlobalTheory.T.eisenstein_basic_second : Ad3.R.B0 → Ad3.R.E2)
    (@GlobalTheory.T.eisenstein_basic_third : Ad3.R.B0 → Ad3.R.E3)
    (@GlobalTheory.T.gaussian_schwartz_bruhat : Ad3.R.GS)
    (@GlobalTheory.T.symplectic_fourier_gaussian : Ad3.R.B0 → Ad3.R.FT)
    (@GlobalTheory.T.archimedean_local_integral : Ad3.R.E5)
    (@GlobalTheory.T.global_functional_equation_h1 : Ad3.R.B0 → Ad3.R.E2 → Ad3.R.H1)
    (@GlobalTheory.T.newform_lift_existence : Ad3.R.B0 → Ad3.R.F0)
    (@GlobalTheory.T.newform_lift_conductor : Ad3.R.B0 → Ad3.R.F0b)
    (@GlobalTheory.T.newform_lift_level : Ad3.R.B0 → Ad3.R.F1)
    (@GlobalTheory.T.newform_lift_level_character : Ad3.R.B0 → Ad3.R.AutomorphicLevelEquivariance)
    (@GlobalTheory.T.newform_lift_local_type : Ad3.R.B0 → Ad3.R.HeckeSumLocalTranslates)
    (@GlobalTheory.T.newform_lift_hecke_eigenvalues : Ad3.R.B0 → Ad3.R.C0 → Ad3.R.C1 → Ad3.R.F0b → Ad3.R.F1 → Ad3.R.AutomorphicLevelEquivariance → Ad3.R.HeckeSumLocalTranslates → Ad3.R.F3)
    (@GlobalTheory.T.newform_lift_whittaker_expansion : Ad3.R.F2)
    (@GlobalTheory.T.newform_lift_rapid_decay : Ad3.R.B0 → Ad3.R.F5)
    (@GlobalTheory.T.newform_lift_fourier_coefficients : Ad3.R.B0 → Ad3.R.C1 → Ad3.R.U2 → Ad3.R.G0 → Ad3.R.G1 → Ad3.R.F0b → Ad3.R.F1 → Ad3.R.F2 → Ad3.R.F3 → Ad3.R.F5 → Ad3.R.F4)
    (@GlobalTheory.T.newform_lift_cuspidality : Ad3.R.F6)
    (@GlobalTheory.T.newform_lift_cusp_form : Ad3.R.B0 → Ad3.R.ConstantTermVanishingAlt)
    (@GlobalTheory.T.newform_lift_local_whittaker : Ad3.Loc2 → Ad3.R.B0 → Ad3.R.U0 → Ad3.R.U1 → Ad3.R.M0 → Ad3.R.M1 → Ad3.R.F0b → Ad3.R.F1 → Ad3.R.F2 → Ad3.R.F3 → Ad3.R.F4 → Ad3.R.F7)
    (@GlobalTheory.T.eisenstein_euler_product : Ad3.R.B0 → Ad3.R.M0 → Ad3.R.F3 → Ad3.R.E0)
    (@GlobalTheory.T.rankin_selberg_euler_product_partial : Ad3.Loc2 → Ad3.R.B0 → Ad3.R.A10 → Ad3.R.M0 → Ad3.R.E4 → Ad3.R.E0 → Ad3.R.E1 → Ad3.R.E2 → Ad3.R.UnramifiedEulerProductIntegral)
    (@GlobalTheory.T.rankin_selberg_euler_product : Ad3.Loc2 → Ad3.R.B0 → Ad3.R.A10 → Ad3.R.E2 → Ad3.R.E3 → Ad3.R.E5 → Ad3.R.UnramifiedEulerProductIntegral → Ad3.R.F2 → Ad3.R.E6)
    (@GlobalTheory.T.hecke_projection_eigenform : Ad3.R.B0 → Ad3.R.C1 → Ad3.R.G1 → Ad3.R.F0b → Ad3.R.F1 → Ad3.R.F3 → Ad3.R.F5 → Ad3.R.G6)
    (@GlobalTheory.T.rankin_selberg_global_identity : Ad3.R.B0 → Ad3.R.A1 → Ad3.R.G0 → Ad3.R.G2a → Ad3.R.G4 → Ad3.R.G5 → Ad3.R.GS → Ad3.R.FT → Ad3.R.F2 → Ad3.R.F5 → Ad3.R.F6 → Ad3.R.ConstantTermVanishingAlt → Ad3.R.E6 → Ad3.R.G6 → Ad3.R.X0)
    (@GlobalTheory.T.rankin_selberg_gamma_bound : Ad3.R.RealPlaceGammaFactors)
    (@GlobalTheory.T.rankin_selberg_archimedean_factor : Ad3.R.HalfPlaneAnalyticIdentities)
    (@GlobalTheory.T.rankin_selberg_l_function_analytic : Ad3.Loc2 → Ad3.R.B0 → Ad3.R.A9 → Ad3.R.LocalGammaFunctionalEquation → Ad3.R.A10 → Ad3.R.A11 → Ad3.R.H1 → Ad3.R.F0b → Ad3.R.F1 → Ad3.R.X0 → Ad3.R.RealPlaceGammaFactors → Ad3.R.HalfPlaneAnalyticIdentities → Ad3.R.X1)
    (@GlobalTheory.T.rankin_selberg_theorem : Ad3.R.B0 → Ad3.R.F0 → Ad3.R.F1 → Ad3.R.F7 → Ad3.R.X1 → Ad3.RS)
end Ad3.R
