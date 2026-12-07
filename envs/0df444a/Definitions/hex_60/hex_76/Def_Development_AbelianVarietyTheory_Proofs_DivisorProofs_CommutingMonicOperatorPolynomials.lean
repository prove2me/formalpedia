-- Prove2me | Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:35.982493+00:00
-- url     : https://prove2.me/theorems/60764945-3b72-5308-9bff-ce04cc9fe137
-- title:
--   Commuting Monic Operator Polynomials
-- statement:
--   Definitions and structural lemmas for Commuting Monic Operator Polynomials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingMonicOperatorPolynomials.lean

import Mathlib
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFinite
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LeviHC
open Formalism.REAL (GlRel qdet)
noncomputable section
namespace GlobalTheory.LeviHC.FactorMod
variable {M : Type} [AddCommGroup M] [Module ℂ M]
def core (K : Submodule ℂ M) (S : Subalgebra ℂ (Module.End ℂ M)) : Submodule ℂ M where
  carrier := {x | ∀ b ∈ S, b x ∈ K}
  add_mem' := fun hx hy b hb => by rw [map_add]; exact K.add_mem (hx b hb) (hy b hb)
  zero_mem' := fun b _ => by rw [map_zero]; exact K.zero_mem
  smul_mem' := fun c x hx b hb => by rw [map_smul]; exact K.smul_mem c (hx b hb)
end GlobalTheory.LeviHC.FactorMod
end


