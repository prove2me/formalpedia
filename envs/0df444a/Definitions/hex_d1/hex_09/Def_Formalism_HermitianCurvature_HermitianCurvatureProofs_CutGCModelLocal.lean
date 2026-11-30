-- Prove2me | Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:07.454649+00:00
-- url     : https://prove2.me/theorems/d1099d41-1c8e-569e-b1d8-07f338d0d0a5
-- title:
--   Cut GCModel Local
-- statement:
--   Definitions and structural lemmas for Cut GCModel Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
section loc
variable {r : ℕ} {TT : ℝ}
def LocOpQ (T : Module.End ℂ (MA.SmQ r TT)) : Prop :=
  ∀ (h₁ h₂ : MA.SmQ r TT) (c : Fin r → ℂ) (V : Set ℂ), IsOpen V →
    (∀ q : MA.Qp r TT, q.1.1 = c → q.1.2 ∈ V → (h₁ : MA.Qp r TT → ℂ) q = (h₂ : MA.Qp r TT → ℂ) q) →
    ∀ q : MA.Qp r TT, q.1.1 = c → q.1.2 ∈ V → (T h₁ : MA.Qp r TT → ℂ) q = (T h₂ : MA.Qp r TT → ℂ) q
end loc
section ent
variable (P : M.Par)
def EntOK (A : MA.A P (MA.DQ P)) : Prop := ∀ π π', LocOpQ (A π π').1
end ent
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


