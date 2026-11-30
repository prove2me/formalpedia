-- Prove2me | Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PsiGeOn
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_PsiGeOn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:54:43.699157+00:00
-- url     : https://prove2.me/theorems/bab64679-33c1-5429-929f-0183e20ef331
-- title:
--   Psi Ge On
-- statement:
--   Definitions and structural lemmas for Psi Ge On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/PsiGeOn.lean

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Int
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)
def PsiGeOn (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (w : D.what₂.places.Pl) (s : ℝ) : Prop :=
  ∀ φ ∈ N, ∃ (a : D.what₂.LL) (z : (D.fm u).ptLat.V), z ∈ locW D.what₂.places w (D.fm u).ptLat.L ∧
    (D.fm u).ptEmb (a • z) = GlobalTheory.Core.Rk.PsiC (D.mem u).C (D.mem u).A (D.mem u).P (D.eMu u (D.jN u φ)) ∧
    (a = 0 ∨ s ≤ (vAdd (D.plEq w) a : ℝ))
end GlobalTheory.Core.Int


