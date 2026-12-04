-- Prove2me | solution 1 for Formalism.L2.Ker.twist_induced_coset_class
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:01:11.080936+00:00
-- url     : https://prove2.me/submissions/c9345731-c3b5-465a-b730-b2317e7d77c6

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_75.hex_b5.Thm_Formalism_L2_Ker_XiIndCClass_of
import Theorems.hex_4c.hex_ce.Thm_Formalism_L2_Ker_twist_induced_class
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution : XiIndCClass := by
  exact Formalism.L2.Ker.XiIndCClass_of (Formalism.L2.Ker.twist_induced_class)
