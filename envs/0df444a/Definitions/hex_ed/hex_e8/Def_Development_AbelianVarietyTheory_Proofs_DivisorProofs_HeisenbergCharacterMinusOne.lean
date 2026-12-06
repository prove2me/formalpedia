-- Prove2me | Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:04:37.884075+00:00
-- url     : https://prove2.me/theorems/ede89d40-474f-5d15-b09d-ab2c43809ea8
-- title:
--   Heisenberg Character Minus One
-- statement:
--   Definitions and structural lemmas for Heisenberg Character Minus One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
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
namespace GlobalTheory.ArchHalfTurn
def cst {F : Type} [Field F] (v : InfinitePlace F) : v.Completion :=
  if v.IsReal then (2 : v.Completion)⁻¹ else (4 : v.Completion)⁻¹
def sgl {F : Type} [Field F] (v : InfinitePlace F) (c : v.Completion) : InfiniteAdeleRing F :=
  Pi.single (M := fun w : InfinitePlace F => w.Completion) v c
end GlobalTheory.ArchHalfTurn


