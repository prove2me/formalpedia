-- Prove2me | Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:26:27.228452+00:00
-- url     : https://prove2.me/theorems/151a08d4-efcc-4332-af7f-525e44ddf2fb
-- title:
--   Lifted Column Multidegree
-- statement:
--   Definitions and structural lemmas for Lifted Column Multidegree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Deg
variable {R : Type*} [CommRing R] {N k : ℕ}
def HomD (d : Fin N → ℕ) (F : MvPolynomial (Fin N × Fin k) R) : Prop :=
  ∀ m ∈ F.support, ∀ i, multideg m i = d i
def eI (i : Fin N) : Fin N → ℕ := fun i' => if i' = i then 1 else 0
open Classical in

def dgS (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (s : ℤ) : Fin N → ℕ :=
  fun i => if i.val < j ∧ IsUsed mu c i then p ^ (s - pos i).toNat else 0
end Deg
section Clause2
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O] {N k : ℕ}
end Clause2
end Formalism.MainNotions.LemmaBAlt


