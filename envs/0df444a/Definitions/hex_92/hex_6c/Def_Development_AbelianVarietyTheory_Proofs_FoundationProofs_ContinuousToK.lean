-- Prove2me | Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToK
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToK
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:35:40.049786+00:00
-- url     : https://prove2.me/theorems/926c445c-be12-55c6-88f3-a55763223881
-- title:
--   Continuous To K
-- statement:
--   Definitions and structural lemmas for Continuous To K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToK.lean

import Mathlib
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_03.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFi
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfJKMem
import Definitions.hex_7e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapConstEqOfIsAlgClosed
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCupProductCoboundaryTheoremStatement
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
namespace GlobalTheory.K4.TopEta
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
section General
variable {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
def toK : geo F K Ω →* (Ω ≃ₐ[K] Ω) :=
  MonoidHom.mk' (fun g => { (g : Ω ≃ₐ[F] Ω).toRingEquiv with commutes' := (TopW.mem_geo _).1 g.2 })
    (fun _ _ => AlgEquiv.ext fun _ => rfl)
end General
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl
end GlobalTheory.K4.TopEta
namespace GlobalTheory.K4
open GlobalTheory.KZ
attribute [local instance] algMdl
end GlobalTheory.K4


