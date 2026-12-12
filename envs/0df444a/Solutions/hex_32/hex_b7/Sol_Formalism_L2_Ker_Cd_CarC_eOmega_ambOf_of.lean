-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.CarC.eOmega_ambOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:54.420146+00:00
-- url     : https://prove2.me/submissions/15a8837f-457d-488f-884b-84ce1336d153

import Mathlib
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Definitions.hex_96.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_AmbOfENeSd
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_0f.hex_be.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndep
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SplitPairOfGen
import Definitions.hex_e0.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_CharacterFactorUnitaryAction
import Definitions.hex_84.hex_64.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdeal
import Definitions.hex_4b.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_GMConjTranspose
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Theorems.hex_c7.hex_a8.Thm_Formalism_L2_Ker_Cd_CarC_eNat_analytic
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f5.hex_c9.Thm_Formalism_L2_Ker_Base_thMM_spec
import Theorems.hex_f2.hex_e4.Thm_Formalism_L2_Ker_Cd_Base_eNat_analytic
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_Ker_Cd_Base_thMM_spec
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_04.hex_d9.Thm_Formalism_L2_Ker_eNat_analytic
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.CarC
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
variable {D : Car} {X : Fields} (s : Cd.Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ) (χ : Cd.TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
namespace Formalism.L2.Ker.Cd.CarC
theorem _root_.solution (hS : B.StdOK) (a b : ℕ) : (Cd.ambOf s B χ cD : Amb X).EOmega a b := by
  intro N N' _ _
  have hA := eNat_analytic B χ (B.thMM_spec hS).1.1 a b (s.lat N) (s.lat N')
  have hc : ContDiff ℂ ⊤ (B.eNat χ a b (s.lat N) (s.lat N')) := hA.contDiff
  exact hc.comp (contDiff_pi.2 fun τ => contDiff_apply ℂ _ (s.iT.symm τ))
end Formalism.L2.Ker.Cd.CarC
