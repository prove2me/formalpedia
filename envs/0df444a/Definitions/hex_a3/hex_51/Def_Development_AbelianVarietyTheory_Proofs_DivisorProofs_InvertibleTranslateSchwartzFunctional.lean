-- Prove2me | Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:33:39.750697+00:00
-- url     : https://prove2.me/theorems/a3514275-11df-5679-8398-3e0a736fb66f
-- title:
--   Invertible Translate Schwartz Functional
-- statement:
--   Definitions and structural lemmas for Invertible Translate Schwartz Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
namespace GlobalTheory.SBHaarDelta
open scoped Topology
section Group
variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
def IsInvForm (L : (G → ℂ) → ℂ) : Prop :=
  (∀ f ∈ SB G, ∀ g ∈ SB G, L (f + g) = L f + L g) ∧ (∀ z : ℂ, ∀ f ∈ SB G, L (z • f) = z * L f) ∧
    ∀ f ∈ SB G, ∀ a : G, L (fun x => f (x + a)) = L f
end Group
section Coord
variable {R : Type} {a b : ℕ}
def coords (Z : Matrix (Fin (b + 2)) (Fin (a + (b + 2))) R) : (Fin (a + (b + 2)) → R) × (Fin b → R) :=
  (fun j => Z ⟨b + 1, by omega⟩ j, fun i => Z ⟨i.1 + 1, by omega⟩ ⟨a + b + 1, by omega⟩)
end Coord
end GlobalTheory.SBHaarDelta


