-- Prove2me | solution 1 for Formalism.L2.Col.rla_cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:24:26.061288+00:00
-- url     : https://prove2.me/submissions/91fa80b5-8664-448d-87e2-a85fbbf958d8

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_3c.hex_63.Def_Formalism_LocalToGlobal_Columns_RecLevelAsm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution {d d' : DecoSet E n ST SG} :
    decoCls n ST SG H d = decoCls n ST SG H d' ↔ ∃ g : UF E n × H, g • d' = d := by
  constructor
  · intro h
    exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  · rintro ⟨g, hg⟩
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, hg⟩))
end Formalism.L2.Col
