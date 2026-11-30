-- Prove2me | Definitions.hex_a0.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ExIota
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ExIota
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:29:44.751281+00:00
-- url     : https://prove2.me/theorems/a0fbee65-9025-5864-bd62-55c7a92c90cc
-- title:
--   Ex Iota
-- statement:
--   Definitions and structural lemmas for Ex Iota, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/ExIota.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSClsD
import Definitions.hex_28.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSTest
import Definitions.hex_57.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSUnit
import Theorems.hex_b4.hex_58.Thm_UpperTheory_V_Z_Sym_Glob_mem_DX
import Theorems.hex_4a.hex_b5.Thm_UpperTheory_V_Z_Sym_Glob_mt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
def dmap {K K' : Type} [Field K] [Field K'] (f : K →+* K') (Δ : K) : DX Δ →* DX (f Δ) :=
  ((GeneralLinearGroup.map (lmap f Δ)).comp (DX Δ).subtype).codRestrict _ fun γ => mem_DX.2 (by
    have e : ∀ y : Lsq K Δ, lmap f Δ (star y) = star (lmap f Δ y) := fun y => by ext <;> simp [lmap]
    refine ⟨?_, ?_⟩
    · change lmap f Δ (mt γ 1 1) = star (lmap f Δ (mt γ 0 0))
      rw [(mt_mem γ).1, e]
    · change lmap f Δ (mt γ 1 0) = -star (lmap f Δ (mt γ 0 1))
      rw [(mt_mem γ).2, map_neg, e])


