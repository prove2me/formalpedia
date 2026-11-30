-- Prove2me | Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:06:23.730767+00:00
-- url     : https://prove2.me/theorems/f738689b-ba9a-48cd-a0d7-1eee958f05d7
-- title:
--   Norm Inter
-- statement:
--   Definitions and structural lemmas for Norm Inter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormInter.lean

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
namespace ImageLatticeRepresentatives
section Reps
variable {V : Type} [AddCommGroup V]
end Reps
section Isom
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end Isom
section Tens
variable {n : Type} [Fintype n] [DecidableEq n]
def asm (x : Fin 4 → n → ℂ) : Fin 4 × n → ℂ := fun w => x w.1 w.2
end Tens
end ImageLatticeRepresentatives
open ImageLatticeRepresentatives
end Formalism.L2.AlgTh


