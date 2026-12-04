-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.restrictNormal_restrictScalars_restrictHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:55:31.899872+00:00
-- url     : https://prove2.me/submissions/da1ecdc4-37b3-462c-a352-71f52a9e895a

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution {F E F' E' : FiniteSubfield} [Fact (F ≤ E)]
    [Fact (F' ≤ E')] [hFF' : Fact (F ≤ F')] [Fact (E ≤ E')] [Fact (F ≤ E')]
    [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal]
    [(E'.1.fixingSubgroup.subgroupOf F'.1.fixingSubgroup).Normal] (g : F'.1.fixingSubgroup) :
    ((restrictHom (E := E') g).restrictScalars F.1).restrictNormal E.1 =
      restrictHom (E := E) (⟨g, IntermediateField.fixingSubgroup_le
        (show F.1 ≤ F'.1 from hFF'.out) g.2⟩ : F.1.fixingSubgroup) := by
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  exact congrArg (fun z : E'.1 ↦ (z : ℚ̄))
    (AlgEquiv.restrictNormal_commutes ((restrictHom (E := E') g).restrictScalars F.1) E.1 x)
end GroundTheory.Global.IdeleClassLimit
