-- Prove2me | Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:56.048026+00:00
-- url     : https://prove2.me/theorems/463d8f82-8f9e-4000-be3a-3c6d7c2cd682
-- title:
--   Three Ne Sq Add Sq
-- statement:
--   Definitions and structural lemmas for Three Ne Sq Add Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.Published.LandherrModel
abbrev Qi : Type := CyclotomicField 4 ℚ
instance cyclo : IsCyclotomicExtension {4} ℚ Qi := by
  have h : @IsCyclotomicExtension {4} ℚ Qi _ _ (CyclotomicField.algebra 4 ℚ) := inferInstance
  convert h
  exact Subsingleton.elim _ _
instance cm : IsCMField Qi := IsCyclotomicExtension.Rat.isCMField Qi (S := {4}) ⟨4, rfl, by norm_num⟩
noncomputable def ii : Qi := IsCyclotomicExtension.zeta 4 ℚ Qi
noncomputable def A : Matrix (Fin 2) (Fin 2) Qi := !![1, ii; -ii, 3]
end GlobalTheory.Published.LandherrModel


