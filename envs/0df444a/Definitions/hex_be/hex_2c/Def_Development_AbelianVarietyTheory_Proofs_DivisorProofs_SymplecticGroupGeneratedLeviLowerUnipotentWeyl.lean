-- Prove2me | Definitions.hex_be.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedLeviLowerUnipotentWeyl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedLeviLowerUnipotentWeyl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:18:11.875035+00:00
-- url     : https://prove2.me/theorems/be2c1dd8-e33d-5507-a5b7-567b265eff5c
-- title:
--   Symplectic Group Generated Levi Lower Unipotent Weyl
-- statement:
--   Definitions and structural lemmas for Symplectic Group Generated Levi Lower Unipotent Weyl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGroupGeneratedLeviLowerUnipotentWeyl.lean

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open private exists_symmetric_X_isUnit_det_add_mul_of_symplectic from Mathlib.LinearAlgebra.SymplecticGroup
namespace GlobalTheory.SpGen
open Matrix
end GlobalTheory.SpGen


