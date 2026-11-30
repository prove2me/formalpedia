-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.eq_iff_eq_of_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:16.774166+00:00
-- url     : https://prove2.me/submissions/14c7b1f0-f996-4af3-9d60-1e797548f789

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function
open GroundTheory.Automorphic.Parabolic
open Function Matrix Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α α' : Type*} [LinearOrder α] [LinearOrder α'] {β : Fin n → α} {γ : Fin n → α'}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : ∀ i j, β i < β j ↔ γ i < γ j) (i j : Fin n) :
    β i = β j ↔ γ i = γ j := by
  constructor
  · intro e
    rcases lt_trichotomy (γ i) (γ j) with hl | he | hg
    · exact absurd ((h i j).2 hl) (by rw [e]; exact lt_irrefl _)
    · exact he
    · exact absurd ((h j i).2 hg) (by rw [e]; exact lt_irrefl _)
  · intro e
    rcases lt_trichotomy (β i) (β j) with hl | he | hg
    · exact absurd ((h i j).1 hl) (by rw [e]; exact lt_irrefl _)
    · exact he
    · exact absurd ((h j i).1 hg) (by rw [e]; exact lt_irrefl _)
end GroundTheory.Automorphic.Parabolic
