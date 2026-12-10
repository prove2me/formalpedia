-- Prove2me | Definitions.hex_eb.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylLatticeAddIffDetPowMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylLatticeAddIffDetPowMul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:50:51.488537+00:00
-- url     : https://prove2.me/theorems/ebdd7d66-a79d-5061-aae7-8588ddc22ce9
-- title:
--   Mem Weyl Lattice Add Iff Det Pow Mul
-- statement:
--   Definitions and structural lemmas for Mem Weyl Lattice Add Iff Det Pow Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylLatticeAddIffDetPowMul.lean

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_02.hex_ed.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylRowDivStable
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
open Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
namespace GlobalTheory.WeylShift
variable (R : Type) [CommRing R]
end GlobalTheory.WeylShift


