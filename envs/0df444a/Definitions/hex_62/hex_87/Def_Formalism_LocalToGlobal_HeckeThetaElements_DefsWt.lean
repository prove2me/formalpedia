-- Prove2me | Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
-- name    : Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:09.129063+00:00
-- url     : https://prove2.me/theorems/6287cba7-bf07-5b81-90bb-54863520991e
-- title:
--   Defs Wt
-- statement:
--   Definitions and structural lemmas for Defs Wt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HeckeThetaElements/DefsWt.lean

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
namespace Formalism.L2.NTheta
def lamAt {R : Ranks} (h : HCParam R) (n : ℕ) : ℚ :=
  if hn : n < R.k - 1 then h.v ⟨n, hn⟩ else if hm : n - (R.k - 1) < R.m then -h.b ⟨n - (R.k - 1), hm⟩ else 0
def kapQ {R : Ranks} (h : HCParam R) (p q : ℕ) : Fin p ⊕ Fin q → ℚ :=
  Sum.elim (fun i => lamAt h i + (q : ℚ) / 2 - ((p : ℚ) - 1) / 2 + (i : ℚ))
    (fun c => lamAt h (p + c) - (p : ℚ) / 2 - ((q : ℚ) - 1) / 2 + (c : ℚ))
def kapW {R : Ranks} (h : HCParam R) (p q : ℕ) : Fin p ⊕ Fin q → ℤ := fun a => ⌊kapQ h p q a⌋
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def wtOf (D : D7) (V : HSp D) (τ : D.what₂.Tau) : Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2 → ℤ :=
  kapW (D.hc τ) _ _
end Formalism.L2.NTheta


