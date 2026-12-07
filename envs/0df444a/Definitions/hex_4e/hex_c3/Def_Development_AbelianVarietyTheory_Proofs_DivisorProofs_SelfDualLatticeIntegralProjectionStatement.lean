-- Prove2me | Definitions.hex_4e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeIntegralProjectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeIntegralProjectionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:02.93627+00:00
-- url     : https://prove2.me/theorems/4ec3d96e-47b6-536b-a7cb-7e0ee4531c0a
-- title:
--   Self Dual Lattice Integral Projection Statement
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Integral Projection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeIntegralProjectionStatement.lean

import Mathlib
import Definitions.hex_28.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeIntegralProjection
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)


