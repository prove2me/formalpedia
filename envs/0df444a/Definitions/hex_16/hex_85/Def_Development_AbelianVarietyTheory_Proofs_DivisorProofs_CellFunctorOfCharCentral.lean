-- Prove2me | Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:36:41.188997+00:00
-- url     : https://prove2.me/theorems/1685294d-06e7-5e57-a781-c48bd86ff25a
-- title:
--   Cell Functor Of Char Central
-- statement:
--   Definitions and structural lemmas for Cell Functor Of Char Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean

import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep
namespace GlobalTheory.LeviBlockExponentLocal
section Cell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
def cellScalar (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ j, (Σ i, c i j) ≃ m' j) (χ' : Levi k m →* ℂˣ)
    (x : relParab k g) : ℂˣ :=
  relDeltaHalf k (fun j i => c i j) (relProj k g x) *
    (relDeltaHalf k c (swapBlocks k c (relProj k g x)))⁻¹ *
      χ' (relEmb k f (swapBlocks k c (relProj k g x)))
end Cell
section Slot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Slot
end GlobalTheory.LeviBlockExponentLocal


