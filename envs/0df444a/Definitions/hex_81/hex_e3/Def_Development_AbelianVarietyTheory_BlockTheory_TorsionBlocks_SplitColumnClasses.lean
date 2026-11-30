-- Prove2me | Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:10:20.168821+00:00
-- url     : https://prove2.me/theorems/81e38f11-59f3-42ff-83df-c653dfcad9b5
-- title:
--   Split Column Classes
-- statement:
--   Definitions and structural lemmas for Split Column Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SplitColumnClasses.lean

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG
def SplitsCompletely (E : Type) [Field E] [NumberField E] (p : ℕ) : Prop :=
  p.Prime ∧ (Formalism.BasicNotions.placesOver E p).ncard = Module.finrank ℚ E
def ColClassSet (D : D7) (L : LevelData D) (u : D.what₂.Word) : Type :=
  letI := D.host.cmStar
  ClassSet
    ((ratPts D.sp.cm.sig D.sp.gram0 (FiniteAdeleRing (𝓞 D.host.F) D.host.F)).subgroupOf
      (UPts D.sp.cm.sig D.sp.gram0 (FiniteAdeleRing (𝓞 D.host.F) D.host.F)))
    ((L u).U.subgroupOf (UPts D.sp.cm.sig D.sp.gram0 (FiniteAdeleRing (𝓞 D.host.F) D.host.F)))
def ClassCount (D : D7) (L : LevelData D) (u : D.what₂.Word) : Prop :=
  (Nat.card (ColClassSet D L u) : ℝ) =
    Formalism.MainNotions.StandardLattice.massI D D.R.k * Formalism.MainNotions.StandardLattice.idxPi D (D.host.g 0) (D.host.g 1) *
      ((((D.mem u).A.T : ℕ) : ℝ) ^ D.R.k - 1) ^ D.R.f
def ColumnClassNumber : Prop :=
  ∀ (D : D7) (L : LevelData D) (u : D.what₂.Word),
    (∀ i : Fin 2, 2 * D.R.f * D.R.k + 1 < D.host.g i) →
    (∀ i : Fin 2, SplitsCompletely D.host.E (D.host.g i)) →
    SplitsCompletely D.host.E (D.mem u).A.T →
    ClassCount D L u
end GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
end


