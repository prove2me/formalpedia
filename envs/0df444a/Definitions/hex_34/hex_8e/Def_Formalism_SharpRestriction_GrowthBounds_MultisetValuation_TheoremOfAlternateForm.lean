-- Prove2me | Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:28:39.747224+00:00
-- url     : https://prove2.me/theorems/348ecaf5-5745-4e66-8413-0edd20a15478
-- title:
--   Theorem Of Alternate Form
-- statement:
--   Definitions and structural lemmas for Theorem Of Alternate Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
section Gen
variable {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V] [Module O V]
  [IsScalarTower O Kf V]
end Gen
section Val
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
abbrev piK : X.G.Kf := algebraMap X.G.O X.G.Kf X.vp
def Rep (x : X.G.Kf) (N : ℤ) : Prop := ∃ u : X.G.Oˣ, x = piK X ^ N * algebraMap X.G.O X.G.Kf (u : X.G.O)
end Val
section Num
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
def muZ (t : ℕ) (w : ℕ → Fin n' → ℤ) (j : ℕ) : ℤ :=
  ∑ s ∈ univ.filter (fun s : Fin n' => ¬ IsOddPos s), w 1 s -
    ∑ s ∈ univ.filter (fun s : Fin n' => IsOddPos s), w j s - ((n' / 2 : ℕ) : ℤ) * t
def clExp (t r : ℕ) (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (j l : ℕ) : ℤ :=
  (Nprime lam0 w j r - Nprime lam0 w j (r - l)) +
    ((n' / 2 : ℕ) : ℤ) * l * ((NN k1 t j : ℤ) - 2 * r + l) + (l : ℤ) * muZ t w j
end Num
section Cii
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
end Cii
section Ciii
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
end Ciii
end Formalism.MainNotions.FormalGroupSystem.Pf


