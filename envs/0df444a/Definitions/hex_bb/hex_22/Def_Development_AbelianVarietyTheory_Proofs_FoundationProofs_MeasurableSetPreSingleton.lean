-- Prove2me | Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:56:04.249166+00:00
-- url     : https://prove2.me/theorems/bb229342-ef7d-4951-926d-4546d68f166f
-- title:
--   Measurable Set Pre Singleton
-- statement:
--   Definitions and structural lemmas for Measurable Set Pre Singleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
section Levels
variable {O : Type} [CommRing O] [IsLocalRing O]
def bar {n : Type} [Fintype n] [DecidableEq n] (H : Subgroup (GL n O)) :
    Set (Matrix n n (IsLocalRing.ResidueField O)) := {B | ∃ h ∈ H, red h.val = B}
end Levels
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def cell (c : 𝓀[F]) : Set F := {x | ∃ y : 𝒪[F], (y : F) = x ∧ IsLocalRing.residue 𝒪[F] y = c}
def pre {m n : Type} (S : Set (Matrix m n 𝓀[F])) : Set (m → n → F) :=
  {x | ∃ A : Matrix m n 𝒪[F], entries A = x ∧ red A ∈ S}
variable [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
end Local
end GlobalTheory.IndexVolume


