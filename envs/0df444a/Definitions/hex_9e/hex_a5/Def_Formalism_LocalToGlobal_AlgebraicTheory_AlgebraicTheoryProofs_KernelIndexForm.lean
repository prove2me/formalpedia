-- Prove2me | Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:25:53.050683+00:00
-- url     : https://prove2.me/theorems/9ea5e99d-33b7-556a-8b22-f866aee7ffac
-- title:
--   Kernel Index Form
-- statement:
--   Definitions and structural lemmas for Kernel Index Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KernelIndexForm.lean

import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_35.hex_32.Thm_Formalism_L2_Th1_H_semicharacterHom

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
open NumberField IsDedekindDomain
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps opU sumU fixedBy semicharacterHom)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV embH volC repsOf xiInd xiS hatS indL)
end Formalism.L2.AlgTh


