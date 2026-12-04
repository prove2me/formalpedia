-- Prove2me | solution 1 for Formalism.L2.G.ServJointF.ColBr.toF_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:03:05.041317+00:00
-- url     : https://prove2.me/submissions/3c3d027c-2a99-4158-8266-3845fb02cf06

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_14.hex_d7.Thm_Formalism_IncomingBounds_Cay_gen
import Theorems.hex_d8.hex_95.Thm_Formalism_L2_G_ServJoint_image_mem_nabla_iff
import Theorems.hex_18.hex_6a.Thm_Formalism_L2_G_ServJoint_level_operator_fixes_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJointF
open Formalism.L2.G.ServJoint
namespace Formalism.L2.G.ServJointF
namespace ColBr
theorem _root_.solution {D : D7} {B : ColBr D} (hB : B.Tied) : (ColBr.toF B).Tied where
  mu := hB.mu
  v0 := fun t F _ => by
    obtain ⟨s0, hOk⟩ := hB.ok
    refine ⟨B.I.jA t ((rV0 D B.A B.Ps B.ψs t).mulVec F), ?_⟩
    have h1 := (hB.sharp.forms t).op_eq ((rV0 D B.A B.Ps B.ψs t).mulVec F)
    rw [level_operator_fixes_image hOk B.Ps B.ψs B.Zs t F] at h1
    exact h1
  gen := fun t F hF => by
    obtain ⟨s0, hOk⟩ := hB.ok
    exact ((hB.sharp.Mtilde t).2 _).1 ((image_mem_nabla_iff hOk B.Ps B.ψs B.Zs t F).2 hF)
  dcPt := hB.dcPt
end ColBr
end Formalism.L2.G.ServJointF
