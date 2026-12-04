-- Prove2me | solution 1 for GlobalTheory.PdvKm.gdet_dvd_initMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:53.698259+00:00
-- url     : https://prove2.me/submissions/992e52e1-0d73-4106-b0d4-c636bb57ded3

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_88.hex_50.Thm_GlobalTheory_PdvKm_gdet_dvd_sq
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
open MvPolynomial
variable {K : Type} [Field K]
namespace GlobalTheory.PdvKm
theorem _root_.solution {n s : ℕ} (I : Fin s → Fin n) (hs : s ≤ n) (he : s = n) : gdet K n ∣ Formalism.GradedWeylDivisibility.initMinor K I hs := by
  subst he
  exact gdet_dvd_sq I hs
end GlobalTheory.PdvKm
