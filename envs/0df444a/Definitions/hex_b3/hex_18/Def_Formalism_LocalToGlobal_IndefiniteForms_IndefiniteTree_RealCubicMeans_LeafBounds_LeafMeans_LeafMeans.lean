-- Prove2me | Definitions.hex_b3.hex_18.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeans
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeans
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:26:50.474533+00:00
-- url     : https://prove2.me/theorems/b3184277-7dc6-55c1-95f9-7a57a0bef1f8
-- title:
--   Leaf Means
-- statement:
--   Definitions and structural lemmas for Leaf Means, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/LeafMeans.lean

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.IndefR.Obj
namespace Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts


