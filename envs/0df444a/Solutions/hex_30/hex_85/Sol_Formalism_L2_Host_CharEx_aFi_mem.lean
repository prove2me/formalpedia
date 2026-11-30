-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.aFi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:13:29.013171+00:00
-- url     : https://prove2.me/submissions/e99445e0-460b-43f2-b1e2-e6742a561b97

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra F L]
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (w : InfinitePlace F) (k : Fˣ) : (aFi F w k : Ideles L) ∈ unitF (L := L) F :=
  Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_union_right _ ⟨(w, k), rfl⟩))
end Formalism.L2.Host.CharEx
