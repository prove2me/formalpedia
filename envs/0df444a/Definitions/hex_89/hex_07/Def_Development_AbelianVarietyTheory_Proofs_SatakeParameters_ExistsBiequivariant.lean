-- Prove2me | Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:49:29.606404+00:00
-- url     : https://prove2.me/theorems/89079d17-594f-595c-a528-e605eee5e5bc
-- title:
--   Exists Biequivariant
-- statement:
--   Definitions and structural lemmas for Exists Biequivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ParahoricVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ}
local notation "e₀" => stdSum (rfl : r + t = r + t)
local notation "E₀" => two (stdSum (rfl : r + t = r + t))
variable (r t) in

def lev (χ : kˣ →* ℂˣ) (hχ : IsTame χ) : Level (GL (Fin (r + t)) k) :=
  (parahoric (Fin r) (Fin t) χ hχ).toLevel.map (reGL (stdSum (rfl : r + t = r + t)))
variable (r t) in

def leftChar (χ : kˣ →* ℂˣ) : parab k (two (stdSum (rfl : r + t = r + t))) →* ℂˣ :=
  (deltaHalf k (Two (Fin r) (Fin t))).comp (leviProj k (two (stdSum (rfl : r + t = r + t)))) *
    (detChar (Fin t) χ).comp
      ((Pi.evalMonoidHom (fun x => GL (Two (Fin r) (Fin t) x) k) true).comp
        (leviProj k (two (stdSum (rfl : r + t = r + t)))))
end GlobalTheory.ParahoricVec


