-- Prove2me | solution 1 for Formalism.L2.Th1.B.KFin.Th0TwoFinal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:06:10.660497+00:00
-- url     : https://prove2.me/submissions/55310f86-c507-4de5-9e03-5bb2e92c06b5

import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LatticePointInKernelSubgroup
import Theorems.hex_aa.hex_18.Thm_Formalism_L2_Th1_B_KFin_lattice_point_in_kernel_subgroup
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_dd.hex_32.Thm_Formalism_L2_Th1_B_Half_norm_x_le_one_of_not_in_kernel
import Theorems.hex_36.hex_63.Thm_Formalism_L2_Th1_B_th0TwoAnalytic
import Theorems.hex_84.hex_05.Thm_Formalism_L2_Th1_E_shiftAnalyticW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KFin
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit GaussOne)
namespace Formalism.L2.Th1.B.KFin
theorem _root_.solution (hP : PointsTwoFinal) : ThetaZeroAtTwo := by
  intro L ι W hU hW ha1 α ω₀ b b' hα hmul hb hb' hnb hnb' hω hc
  obtain ⟨p1, p2, p3⟩ := hP L ι W hU hW ha1 α ω₀ b b' hα hmul hb hb' hnb hnb' hω hc
  have ht0 : ω₀ / 2 ∉ L.lattice := fun h => p1 (lattice_point_in_kernel_subgroup hU _ h)
  have hx : ‖px W (ptW 2 L ι W (ω₀ / 2))‖ ≤ 1 := Half.norm_x_le_one_of_not_in_kernel _ p1
  have hI : Formalism.L2.Th1.A.IntModel W := ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1⟩
  obtain ⟨q1, q2⟩ := th0TwoAnalytic L ι W hU hI α ω₀ b b' hα hmul hω ht0 hb hb' hnb hnb' p3 hx
    (fun z hz => Half.norm_x_le_one_of_not_in_kernel _ (p2 z hz))
  exact ⟨q1, q2, Formalism.L2.Th1.E.shiftAnalyticW 2 L ι W hU hW ω₀ hω ht0 hx q2⟩
end Formalism.L2.Th1.B.KFin
