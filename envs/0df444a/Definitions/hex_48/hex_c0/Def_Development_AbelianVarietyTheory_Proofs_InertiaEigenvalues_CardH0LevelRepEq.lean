-- Prove2me | Definitions.hex_48.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH0LevelRepEq
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH0LevelRepEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:51.361861+00:00
-- url     : https://prove2.me/theorems/48c0954f-d55b-4d7d-a724-65b8f16bff86
-- title:
--   Card H0 Level Rep Eq
-- statement:
--   Definitions and structural lemmas for Card H0 Level Rep Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardH0LevelRepEq.lean

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_ShapeNeg_levRep_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
namespace GlobalTheory.ShapeNeg
def invariantsOfKilledLevelEquiv {O : Type} [CommRing O] {G : Type} [Group G] {M : Type} [AddCommGroup M]
    [Module O M] (ρ : Representation O G M) (c : O) :
    ReciprocityTheory.Gal.H0 (levRep ρ c) ≃
      LinearMap.ker (c • LinearMap.id : ρ.invariants →ₗ[O] ρ.invariants) where
  toFun x := ⟨⟨x.1.val, fun g => by
      have h : levRep ρ c g x.1 = x.1 := x.2 g
      have := congrArg Lev.val h
      rwa [levRep_val] at this⟩, by
      apply Subtype.ext
      show c • x.1.val = 0
      exact Lev.smul_val x.1⟩
  invFun y := ⟨Lev.mk y.1.1 (by
      have h : (c • LinearMap.id : ρ.invariants →ₗ[O] ρ.invariants) y.1 = 0 := y.2
      exact congrArg Subtype.val h), by
      show ∀ g, _
      intro g
      apply Lev.ext
      rw [levRep_val, Lev.val_mk]
      exact y.1.2 g⟩
  left_inv x := by
    apply Subtype.ext
    apply Lev.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
end GlobalTheory.ShapeNeg


