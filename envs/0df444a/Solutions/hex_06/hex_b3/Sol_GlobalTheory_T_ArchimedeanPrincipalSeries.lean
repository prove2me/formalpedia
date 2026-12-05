-- Prove2me | solution 1 for GlobalTheory.T.ArchimedeanPrincipalSeries
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:23:29.610962+00:00
-- url     : https://prove2.me/submissions/9c5f8776-ee05-47d5-bcf2-57c042daa95e

import Mathlib
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeriesStatement
import Theorems.hex_74.hex_0f.Thm_GlobalTheory_CompanionTheory_ArchPI_archPI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
set_option maxHeartbeats 1000000
theorem solution : StArchPI := by
  first | exact @GlobalTheory.CompanionTheory.ArchPI.archPI | exact GlobalTheory.CompanionTheory.ArchPI.archPI | (intros; apply GlobalTheory.CompanionTheory.ArchPI.archPI <;> assumption)
