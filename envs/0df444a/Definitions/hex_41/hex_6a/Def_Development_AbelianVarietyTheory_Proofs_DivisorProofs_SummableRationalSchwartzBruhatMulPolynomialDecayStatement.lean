-- Prove2me | Definitions.hex_41.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableRationalSchwartzBruhatMulPolynomialDecayStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableRationalSchwartzBruhatMulPolynomialDecayStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:09:19.00158+00:00
-- url     : https://prove2.me/theorems/416a42eb-9a6b-56e0-ad1d-25177ad562df
-- title:
--   Summable Rational Schwartz Bruhat Mul Polynomial Decay Statement
-- statement:
--   Definitions and structural lemmas for Summable Rational Schwartz Bruhat Mul Polynomial Decay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableRationalSchwartzBruhatMulPolynomialDecayStatement.lean

import Mathlib
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableRationalSchwartzBruhatMulPolynomialDecay
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical


