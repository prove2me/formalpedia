-- Prove2me | Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:56:26.595702+00:00
-- url     : https://prove2.me/theorems/73e515aa-bf1b-5f07-93a7-ed08a837ae3e
-- title:
--   Packet Statement Of Genus Classes
-- statement:
--   Definitions and structural lemmas for Packet Statement Of Genus Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PacketStatementOfGenusClasses.lean

import Definitions.hex_09.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_ConcTop
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.ConcTop
def RowRec (𝒞 : FamClass) (P : D7 → Prop) : Prop :=
  Closed 𝒞 fun Fm _ => ∀ x (i : Fm.Ix x), P (Fm.D x i)
def RowCount (𝒞 : FamClass) : Prop :=
  Closed 𝒞 fun Fm _ => FamilyMassVolumeBounds Fm → FamilyLevelConditionAdmitted Fm →
    ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ClassNumberFormula₂ (Fm.D x i) (Fm.ex x hx i).lev
def RowClsTie (𝒞 : FamClass) : Prop :=
  Closed 𝒞 fun Fm _ => ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Nonempty (Formalism.MainNotions.Gaps.CC.ClsTie (Fm.D x i))
section LH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end LH
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
end


