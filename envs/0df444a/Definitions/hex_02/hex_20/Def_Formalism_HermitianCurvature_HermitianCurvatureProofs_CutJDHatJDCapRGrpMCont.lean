-- Prove2me | Definitions.hex_02.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMCont
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMCont
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:43:35.426458+00:00
-- url     : https://prove2.me/theorems/02200f2b-e9f9-571e-a6f7-c35d7bd81dcf
-- title:
--   Cut JDHat JDCap RGrp MCont
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDCap RGrp MCont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMCont.lean

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP
noncomputable section
section tdUv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
def tdUv (r : ℕ) (Y : ℂ) : ℕ → Fin 2 → (((Fin r → ℂ) → X) → (Fin r → ℂ) → X)
  | 0, b => if b = 0 then id else fun _ => 0
  | 1, b => if h : 1 ≤ r then (if b = 0 then fun f => Y • f - pbOp ⟨r - 1, by omega⟩ f else cbiOp ⟨r - 1, by omega⟩)
      else fun _ => 0
  | m + 2, b => if h : m + 2 ≤ r then
        fun f => Y • tdUv r Y (m + 1) b f - pbOp ⟨r - (m + 2), by omega⟩ (tdUv r Y (m + 1) b f) -
          cbOp ⟨r - (m + 1), by omega⟩ (cbiOp ⟨r - (m + 2), by omega⟩ (tdUv r Y m b f))
      else fun _ => 0
end tdUv
def JDRvCont : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (r : ℕ) (Y : ℂ) (O : Set (Fin r → ℂ)), IsOpen O → O ⊆ OmX r →
    ∀ f : (Fin r → ℂ) → X, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f O → ∀ c ∈ O, ∀ b : Fin 2,
      tdUv r Y r b f c = Q.cmp (Q.vABs r Y r) b f c
end
end Formalism.FourierDecayAlt.P.CutMP


