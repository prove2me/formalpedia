-- Prove2me | Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:57.598289+00:00
-- url     : https://prove2.me/theorems/61d5da76-991b-518b-b0a2-a334dafa7b8b
-- title:
--   Bijective Restriction Four Term Complex Of Exhaustion
-- statement:
--   Definitions and structural lemmas for Bijective Restriction Four Term Complex Of Exhaustion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
namespace GlobalTheory.CxTowerTwo
universe u u'
section Gen
variable {C₁ : Type u} [Category.{0} C₁] {C₂ : Type u'} [Category.{0} C₂]
variable {K : Cx C₁} {K' : Cx C₂} (m : CxMap K K')
end Gen
section Lvl
variable {C : Type u} [Category.{0} C]
def lvl (K : Cx C) {P P' : ObjectProperty C} (h : P ≤ P') : CxMap (K.res P'.ι) (K.res P.ι) where
  G := ObjectProperty.ιOfLE h
  a0 _ := AddMonoidHom.id _
  a1 _ := AddMonoidHom.id _
  a2 _ := AddMonoidHom.id _
  a3 _ := AddMonoidHom.id _
  compDegreeZero_natural _ _ := rfl
  compDegreeOne_natural _ _ := rfl
  compDegreeTwo_natural _ _ := rfl
  comp_commutes_diffZero _ _ := rfl
  comp_commutes_diffOne _ _ := rfl
  comp_commutes_diffTwo _ _ := rfl
end Lvl
section Glue
variable {C : Type u} [Category.{0} C] {Q : ℕ → ObjectProperty C}
theorem ex2 (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (T T' : C) :
    ∃ n, Q n T ∧ Q n T' := by
  obtain ⟨a, ha⟩ := hex T
  obtain ⟨b, hb⟩ := hex T'
  exact ⟨max a b, hQ _ _ _ (le_max_left _ _) ha, hQ _ _ _ (le_max_right _ _) hb⟩
theorem ex3 (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (T T' T'' : C) :
    ∃ n, Q n T ∧ Q n T' ∧ Q n T'' := by
  obtain ⟨a, ha, ha'⟩ := ex2 hQ hex T T'
  obtain ⟨b, hb⟩ := hex T''
  exact ⟨max a b, hQ _ _ _ (le_max_left _ _) ha, hQ _ _ _ (le_max_left _ _) ha',
    hQ _ _ _ (le_max_right _ _) hb⟩
variable (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (M : Coef C)
def glue0 (g : ∀ n, (M.res (Q n).ι).c0) : M.c0 := fun T ↦
  g (hex T).choose ⟨T, (hex T).choose_spec⟩
def glue1 (g : ∀ n, (M.res (Q n).ι).c1) : M.c1 := fun T T' φ ↦
  g (ex2 hQ hex T T').choose ⟨T, (ex2 hQ hex T T').choose_spec.1⟩
    ⟨T', (ex2 hQ hex T T').choose_spec.2⟩ (ObjectProperty.homMk φ)
def glue2 (g : ∀ n, (M.res (Q n).ι).c2) : M.c2 := fun T T' T'' φ ψ ↦
  g (ex3 hQ hex T T' T'').choose ⟨T, (ex3 hQ hex T T' T'').choose_spec.1⟩
    ⟨T', (ex3 hQ hex T T' T'').choose_spec.2.1⟩ ⟨T'', (ex3 hQ hex T T' T'').choose_spec.2.2⟩
    (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ)
end Glue
end GlobalTheory.CxTowerTwo


