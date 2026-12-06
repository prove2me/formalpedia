-- Prove2me | Definitions.hex_3c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:23.196855+00:00
-- url     : https://prove2.me/theorems/3c1962bd-039e-5334-a763-c9d3005db265
-- title:
--   Symplectic Block Basis Orthogonal Statement
-- statement:
--   Definitions and structural lemmas for Symplectic Block Basis Orthogonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBlockBasisOrthogonalStatement.lean

import Mathlib
import Definitions.hex_d6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonal
import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus


