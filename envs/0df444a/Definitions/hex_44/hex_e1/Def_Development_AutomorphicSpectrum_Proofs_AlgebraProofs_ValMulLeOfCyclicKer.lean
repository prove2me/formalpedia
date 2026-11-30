-- Prove2me | Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:50:22.211444+00:00
-- url     : https://prove2.me/theorems/44e19313-6b34-5fa8-b483-307c1859bc81
-- title:
--   Val Mul Le Of Cyclic Ker
-- statement:
--   Definitions and structural lemmas for Val Mul Le Of Cyclic Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
section Proj
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
  [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
end Proj
section Sq
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
end Sq
section Step
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
end Step
section Flag
variable {F : Type} [Field F] {n : ℕ}
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s)
end Flag
section Main
end Main
end GlobalTheory.CompanionTheory.Ar.Num.PtInj


