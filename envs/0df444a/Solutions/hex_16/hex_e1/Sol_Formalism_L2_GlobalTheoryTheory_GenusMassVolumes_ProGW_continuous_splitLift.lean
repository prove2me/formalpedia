-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.continuous_splitLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:08:15.068727+00:00
-- url     : https://prove2.me/submissions/efa22d1e-c90d-4ee1-9985-a51e62f72c54

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_5e.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_continuous_pairMat
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
open Formalism.UG.P
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution [TopologicalSpace R] [IsTopologicalRing R] (J₁ : Matrix n n R) (hJ : IsUnit J₁.det) :
    Continuous (splitLift J₁ hJ) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun u : GL n R => pairMat (u : Matrix n n R) (J₁ * ((u⁻¹ : GL n R) : Matrix n n R) * J₁⁻¹)ᵀ
    exact continuous_pairMat Units.continuous_val
      (((continuous_const.matrix_mul Units.continuous_coe_inv).matrix_mul continuous_const).matrix_transpose)
  · show Continuous fun u : GL n R => pairMat ((u⁻¹ : GL n R) : Matrix n n R) (J₁ * (u : Matrix n n R) * J₁⁻¹)ᵀ
    exact continuous_pairMat Units.continuous_coe_inv
      (((continuous_const.matrix_mul Units.continuous_val).matrix_mul continuous_const).matrix_transpose)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
