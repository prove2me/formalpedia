-- Prove2me | Definitions.hex_66.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveSections
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:41:27.921509+00:00
-- url     : https://prove2.me/theorems/667ecccd-14dc-5603-88ba-fbf164d131e9
-- title:
--   Bergman Projective Sections
-- statement:
--   Definitions and structural lemmas for Bergman Projective Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjectiveSections.lean

import Mathlib
import Definitions.hex_a4.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveVolume
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP MvPolynomial
open scoped ComplexConjugate ENNReal ContDiff
noncomputable section
variable {N : ℕ}
namespace ProjFS
end ProjFS
open ProjFS
open Classical in

def polySection (P : MvPolynomial (Fin (N + 1)) ℂ) : Fin (N + 1) → CP N → ℂ :=
  fun j x => if x ∈ chartDomain j then eval (chartVec j (chartCoord j x)) P else 0
def polySectionLin : MvPolynomial (Fin (N + 1)) ℂ →ₗ[ℂ] (Fin (N + 1) → CP N → ℂ) where
  toFun := polySection
  map_add' P Q := by
    funext j x; simp only [polySection, Pi.add_apply]; split_ifs <;> simp
  map_smul' c P := by
    funext j x; simp only [polySection, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
instance (n : ℕ) : FiniteDimensional ℂ (homogeneousSubmodule (Fin (N + 1)) ℂ n) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Fin (N + 1)) ℂ n)
def polySections (N n : ℕ) : Submodule ℂ (Fin (N + 1) → CP N → ℂ) :=
  LinearMap.range ((polySectionLin (N := N)).domRestrict (homogeneousSubmodule (Fin (N + 1)) ℂ n))
instance (n : ℕ) : FiniteDimensional ℂ (polySections N n) := by
  unfold polySections; infer_instance
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


