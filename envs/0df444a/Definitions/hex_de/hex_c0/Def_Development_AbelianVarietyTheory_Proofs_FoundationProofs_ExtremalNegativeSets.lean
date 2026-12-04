-- Prove2me | Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:18:18.003191+00:00
-- url     : https://prove2.me/theorems/dec0dcf8-ba9f-50fc-9c3c-a86afc6210bb
-- title:
--   Extremal Negative Sets
-- statement:
--   Definitions and structural lemmas for Extremal Negative Sets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExtremalNegativeSets.lean

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_c7.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeightFlagWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeightFlagWeyl
namespace GlobalTheory.Cmp.ExtremalNegativeSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Idx
variable {n : ℕ} {ε : Fin n → Bool}
end Idx
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end GlobalTheory.Cmp.ExtremalNegativeSets
end


