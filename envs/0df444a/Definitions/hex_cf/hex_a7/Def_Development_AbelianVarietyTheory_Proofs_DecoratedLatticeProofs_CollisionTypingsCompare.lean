-- Prove2me | Definitions.hex_cf.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CollisionTypingsCompare
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CollisionTypingsCompare
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:20:28.785295+00:00
-- url     : https://prove2.me/theorems/cfa76704-8503-572f-ab66-0b7eceaff81b
-- title:
--   Collision Typings Compare
-- statement:
--   Definitions and structural lemmas for Collision Typings Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CollisionTypingsCompare.lean

import Mathlib
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_WordData
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
namespace GlobalTheory.CollCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Deg GlobalTheory.IndefiniteRowSideFullHecke.WordCollisionBound
def CappedBound : Prop :=
  ∀ Cg cb Cu cT CT CW : ℝ, 0 < cb → 0 < cT →
    ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
      ∀ (D : D7) (L : ℝ) (X : HidaSetting D) (Y : Full X) (hF : FinX Y) (u : D.what₂.Word),
        (∀ w, Tr D w ≤ Real.exp L ^ (CW * D.R.m)) →
        1 < L → WordData D u → Sizes D L u C' Cl Cg cb Cu cT CT →
        Formalism.BasicNotions.Ties D → Formalism.MainNotions.LocalBesselAndTopKernel.FamilyMidVolume D → Nonempty (SIso D.s (sOf hF)) →
        ConcTie X Y → (Y.tO u u).AbsConv →
        (Y.tO u u).pairAbs ((Y.tO u u).big (Y.tO u u).nzSet) ≤
          Real.exp (-((1 / 3 : ℝ) * D.R.k * D.R.f * Real.log D.R.k)) *
            (duC X Y u ^ 2 / DstC X + duC X Y u)
end GlobalTheory.CollCompare


