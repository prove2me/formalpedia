-- Prove2me | Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:03:53.161845+00:00
-- url     : https://prove2.me/theorems/dc658e3f-bc77-56d6-bf22-4002cc4d5f14
-- title:
--   Schwartz Family Finite Dim Span
-- statement:
--   Definitions and structural lemmas for Schwartz Family Finite Dim Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
namespace GlobalTheory.SliceFinDim
section Abstract
variable {V : Type} [AddCommGroup V] [Module ℂ V]
noncomputable def triSol (c : ℕ → ℕ → ℂ) : ℕ → ℂ
  | n => (n : ℂ) - ∑ m : Fin n, triSol c m * c n m
decreasing_by exact m.2
end Abstract
section Slices
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
def slice (y : κ → Ainf F) : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → Af F) → ℂ) where
  toFun Φ z := Φ (fun i => GlobalTheory.HeisSchA.mk (y i) (z i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Slices
end GlobalTheory.SliceFinDim


