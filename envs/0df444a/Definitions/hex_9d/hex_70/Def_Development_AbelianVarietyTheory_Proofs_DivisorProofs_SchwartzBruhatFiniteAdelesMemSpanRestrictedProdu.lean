-- Prove2me | Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:16:09.493004+00:00
-- url     : https://prove2.me/theorems/9d70105a-72d8-5fe2-86fe-e69210e8b87d
-- title:
--   Schwartz Bruhat Finite Adeles Mem Span Restricted Produ
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Finite Adeles Mem Span Restricted Produ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]
def intG (v : Pl F) : AddSubgroup (Fv F v) := (v.adicCompletionIntegers F).toSubring.toAddSubgroup
def IsBox (B : ∀ v : Pl F, AddSubgroup (Fv F v)) : Prop :=
  (∀ v, IsOpen (B v : Set (Fv F v))) ∧ (∀ v, B v ≤ intG v) ∧ ∀ᶠ v in cofinite, B v = intG v
def locInd (B : ∀ v : Pl F, AddSubgroup (Fv F v)) {κ : Type} (r : κ → Af F) (v : Pl F) : (κ → Fv F v) → ℂ :=
  Set.indicator {x | ∀ i, x i - evalV F v (r i) ∈ B v} 1
end GlobalTheory.SBSpan
end


