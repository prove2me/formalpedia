-- Prove2me | solution 1 for Formalism.IndefR.TopMult.ga_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:04:49.330436+00:00
-- url     : https://prove2.me/submissions/6f2b164e-dd45-45f4-9eff-a7a203530215

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_c6.hex_ed.Thm_Formalism_IndefR_TopMult_mem_GfC_of_psiT
import Theorems.hex_eb.hex_44.Thm_Formalism_IndefR_Eqv_infMat_infOnly
import Theorems.hex_fe.hex_2f.Thm_Formalism_IndefR_Eqv_infMat_thetaC
import Theorems.hex_83.hex_96.Thm_Formalism_IndefR_Eqv_infOnly_mem_GinfC
import Theorems.hex_ca.hex_2c.Thm_Formalism_IndefR_Eqv_matA_mul
import Theorems.hex_a4.hex_30.Thm_Formalism_IndefR_Eqv_matA_one
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace Formalism.IndefR.TopMult
theorem _root_.solution (g : GA D V) : ∃ h ∈ GfC V, ∃ a ∈ GinfC V, g = h * a := by
  refine ⟨g * (Eqv.infOnly D V g)⁻¹, mem_GfC_of_psiT fun τ => ?_, Eqv.infOnly D V g, Eqv.infOnly_mem_GinfC D V g,
    (inv_mul_cancel_right g _).symm⟩
  have h1 : (Eqv.matA D V g).map (Eqv.psiT D τ) = (Eqv.matA D V (Eqv.infOnly D V g)).map (Eqv.psiT D τ) := by
    rw [← Eqv.infMat_thetaC, ← Eqv.infMat_thetaC, Eqv.infMat_infOnly]
  rw [Eqv.matA_mul, Matrix.map_mul, h1, ← Matrix.map_mul, ← Eqv.matA_mul, mul_inv_cancel, Eqv.matA_one,
    Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.IndefR.TopMult
