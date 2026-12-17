-- Prove2me | Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockPointHarmonicDegreeFlag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockPointHarmonicDegreeFlag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:39:44.745658+00:00
-- url     : https://prove2.me/theorems/3f6c5270-3ec2-572a-b2f6-70cef03fa200
-- title:
--   Block Point Harmonic Degree Flag
-- statement:
--   Definitions and structural lemmas for Block Point Harmonic Degree Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockPointHarmonicDegreeFlag.lean

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
noncomputable section
namespace GlobalTheory.SwapDefect
open GlobalTheory.FlagFormDeg GlobalTheory.BlockPoint GlobalTheory.FlagAnti
section General
variable {V : Type} [Fintype V] [DecidableEq V]
end General
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
def rt (e : ι × Fin N × Fin N) : Pol ι N := X (e.1, e.2.2) - X (e.1, e.2.1)
def sw (σ : ι) (a b : Fin N) (e : ι × Fin N × Fin N) : ι × Fin N × Fin N :=
  if e.1 = σ then (e.1, Equiv.swap a b e.2.1, Equiv.swap a b e.2.2) else e
end GlobalTheory.SwapDefect
end


