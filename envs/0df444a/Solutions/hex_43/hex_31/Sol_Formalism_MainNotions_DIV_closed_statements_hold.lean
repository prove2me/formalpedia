-- Prove2me | solution 1 for Formalism.MainNotions.DIV.closed_statements_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:57.634217+00:00
-- url     : https://prove2.me/submissions/6ea64192-25a4-4a27-9eaf-d6b670028195

import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv
import Definitions.hex_06.hex_ca.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjA
import Definitions.hex_79.hex_cf.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjB
import Definitions.hex_99.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjC
import Definitions.hex_d0.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvGLatProj
import Definitions.hex_f3.hex_da.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvGLatHerm
import Definitions.hex_90.hex_3c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjGram
import Definitions.hex_bd.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjRows
import Definitions.hex_85.hex_75.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvRatKer
import Definitions.hex_45.hex_48.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvFormEq
import Definitions.hex_11.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvTransferIdx
import Definitions.hex_81.hex_9e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvTransfer
import Definitions.hex_7a.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTLower
import Definitions.hex_8f.hex_87.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTScale
import Definitions.hex_80.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTCoefTop
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Theorems.hex_dc.hex_c1.Thm_ChkDv_c2a
import Theorems.hex_f9.hex_8b.Thm_ChkDv_c2b
import Theorems.hex_4e.hex_d7.Thm_ChkDv_c2c
import Theorems.hex_88.hex_51.Thm_ChkDv_c2d
import Theorems.hex_91.hex_3a.Thm_ChkDv_c2dE
import Theorems.hex_e4.hex_60.Thm_ChkDv_c4a
import Theorems.hex_95.hex_b8.Thm_ChkDv_c4b
import Theorems.hex_9d.hex_bf.Thm_ChkDv_c7
import Theorems.hex_30.hex_27.Thm_ChkDv_c7E
import Theorems.hex_57.hex_c0.Thm_ChkDv_c8
import Theorems.hex_fd.hex_73.Thm_ChkDv_c8b
import Theorems.hex_0f.hex_4e.Thm_P2M_ChkDv_c2E__b5eee42556a7
import Theorems.hex_75.hex_5a.Thm_PI_WGL_gTLower_of
import Theorems.hex_33.hex_49.Thm_division_form_eq
import Theorems.hex_d8.hex_1b.Thm_division_transfer_indices
import Theorems.hex_83.hex_a6.Thm_division_transfer_ranks
import Theorems.hex_1d.hex_55.Thm_gTLower_of
import Theorems.hex_5c.hex_e2.Thm_g_lattice_hermitian
import Theorems.hex_4d.hex_c0.Thm_g_lattice_projection
import Theorems.hex_c7.hex_e7.Thm_gelfand_tsetlin_scaling
import Theorems.hex_ac.hex_73.Thm_gelfand_tsetlin_top_coeff
import Theorems.hex_d2.hex_31.Thm_projection_degree_bound
import Theorems.hex_5c.hex_fb.Thm_projection_gram_det
import Theorems.hex_cd.hex_76.Thm_projection_kernel_index
import Theorems.hex_62.hex_ea.Thm_projection_rows_bound
import Theorems.hex_d6.hex_a9.Thm_projection_sandwich
import Theorems.hex_5d.hex_f2.Thm_rational_kernel_division


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
namespace Formalism.MainNotions.DIV
theorem _root_.solution : Formalism.MainNotions.PrimeDegreeVariant.ConclusionC := by
  obtain ⟨C, hC⟩ := division_transfer_indices
  exact ⟨ChkDv.c2a projection_sandwich g_lattice_projection, ChkDv.c2b projection_degree_bound g_lattice_projection,
    ChkDv.c2c projection_kernel_index g_lattice_projection, ChkDv.c2d projection_gram_det g_lattice_projection g_lattice_hermitian,
    ChkDv.c2E' projection_sandwich projection_degree_bound projection_kernel_index, ChkDv.c2dE.1 projection_gram_det,
    ⟨C, ChkDv.c4a division_transfer_ranks, ChkDv.c4b C hC⟩, gTLower_of Formalism.BasicNotions.factDelDualNabla, gelfand_tsetlin_scaling, gelfand_tsetlin_top_coeff,
    ChkDv.c7 projection_rows_bound g_lattice_projection g_lattice_hermitian, ChkDv.c7E.1 projection_rows_bound,
    ChkDv.c8 rational_kernel_division, ChkDv.c8b division_form_eq⟩
end Formalism.MainNotions.DIV
