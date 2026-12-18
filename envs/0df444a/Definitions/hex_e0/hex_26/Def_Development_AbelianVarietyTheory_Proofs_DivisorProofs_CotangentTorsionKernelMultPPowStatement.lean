-- Prove2me | Definitions.hex_e0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionKernelMultPPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionKernelMultPPowStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:37:39.498261+00:00
-- url     : https://prove2.me/theorems/e026c046-c4c4-516c-870d-bb69e69d6354
-- title:
--   Cotangent Torsion Kernel Mult PPow Statement
-- statement:
--   Definitions and structural lemmas for Cotangent Torsion Kernel Mult PPow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentTorsionKernelMultPPowStatement.lean

import Mathlib
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionKernelMultPPow
import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturality
import Definitions.hex_4f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega


