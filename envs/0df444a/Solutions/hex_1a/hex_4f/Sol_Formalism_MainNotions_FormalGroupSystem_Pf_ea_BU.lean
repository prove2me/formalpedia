-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_BU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:32.111197+00:00
-- url     : https://prove2.me/submissions/02406cb2-95cc-4be7-bbce-676cb18d42ca

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Theorems.hex_d8.hex_56.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_lowN
import Theorems.hex_3d.hex_5e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_two_lt
import Theorems.hex_cb.hex_78.Thm_Formalism_InvariantFactorPaths_G7_kernel_b_generic
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hNm : ea_RestNorm Y) (hS : ea_RestSU X Y) (hJ : ea_BrJet X)
    (hSc : ea_BrScale X) (hC : ea_BrClass X) (hN : ea_BrNum X) : RestBU X Y D := by
  intro hA v j hj i hi
  refine ea_lowN D Y hNm hS hA v j (fun I => PIvS X j I (fun _ => i) v) _ ?_
  intro K' _ _ _ vp u F hvp hnp hu hcls I n
  have := charZero_K' p K'
  rcases hSc v j i K' F I n with h0 | h2
  · rw [h0, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg p) _
  rw [h2]
  rcases hJ v j K' F I n with h0 | ⟨n', h1⟩
  · rw [h0, mul_zero, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg p) _
  · rw [h1, ← (hN v j hj).2.1]
    exact Formalism.InvariantFactorPaths.G7.kernel_b_generic K' p _ _ _ i _ vp _ (ea_TT X v) _ _ (ea_hp X v j) (ea_Ic X v j I)
      (ea_two_lt X v) hnp (Finset.mem_Icc.1 hi).1 hvp (fun s => hu _) (hC v j K' vp u F hcls) n'
end Formalism.MainNotions.FormalGroupSystem.Pf
