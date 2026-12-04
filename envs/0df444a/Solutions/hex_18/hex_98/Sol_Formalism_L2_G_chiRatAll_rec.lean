-- Prove2me | solution 1 for Formalism.L2.G.chiRatAll_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:26:32.2349+00:00
-- url     : https://prove2.me/submissions/53c7fef6-9639-4289-9f32-68f540d396dc

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Theorems.hex_58.hex_04.Thm_Formalism_L2_G_chi_mem_subfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.G
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (h : LevelZeroCharacterRational T u) :
    ChiRatAll ((T u).cls0).lev D.what₂.embLL := by
  intro κ
  exact RingHom.mem_fieldRange.1 (chi_mem_subfield ((T u).glev0) D.what₂.embLL.fieldRange
    (fun i v hv x => RingHom.mem_fieldRange.2 (h i v hv x)) (fun _ _ _ b hb => absurd hb (Nat.not_lt_zero b)) κ)
end Formalism.L2.G
