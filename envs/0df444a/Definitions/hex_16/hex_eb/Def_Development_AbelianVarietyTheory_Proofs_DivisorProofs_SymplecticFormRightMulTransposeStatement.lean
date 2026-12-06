-- Prove2me | Definitions.hex_16.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRightMulTransposeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRightMulTransposeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:30.05906+00:00
-- url     : https://prove2.me/theorems/16ebdbfa-499d-598d-a801-c1af1b54661d
-- title:
--   Symplectic Form Right Mul Transpose Statement
-- statement:
--   Definitions and structural lemmas for Symplectic Form Right Mul Transpose Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticFormRightMulTransposeStatement.lean

import Mathlib
import Definitions.hex_6f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRightMulTranspose
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv


