-- Prove2me | Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:22.95175+00:00
-- url     : https://prove2.me/theorems/1a25f1b6-2529-45c2-a75a-61b8f050384d
-- title:
--   Poly Expand
-- statement:
--   Definitions and structural lemmas for Poly Expand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
section Good
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
def Gd (F : ℤ → Submodule LL V) (h : ℤ) (A : ι → PowerSeries LL) (v : ι → V) : Prop :=
  ∀ i : ℕ, ∑ j, coeff i (A j) • v j ∈ F (h - i)
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
def Fv (LL V : Type*) [Field LL] [AddCommGroup V] [Module LL V] (a : ℤ) : Submodule LL V :=
  if 0 < a then ⊥ else ⊤
end Good
section Div
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
def Dv (O : Type*) [CommRing O] [Algebra O LL] (y : Z → PowerSeries LL) : Prop :=
  ∀ a : A, ∃ (o : O) (a' : A), ∀ z, ev z a = C (algebraMap O LL o) + y z * ev z a'
variable {ev}
end Div
section Num
end Num
end Formalism.MainNotions.N.Ln34.LevelExpansions
end


