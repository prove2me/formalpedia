-- Prove2me | Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:09.19022+00:00
-- url     : https://prove2.me/theorems/5daf1a10-b36a-514a-a84b-e61132f6664b
-- title:
--   Ker Constant Coeff Eq Span
-- statement:
--   Definitions and structural lemmas for Ker Constant Coeff Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
namespace projTuple
abbrev lineBC : LinSys ℚ := (projSys ℚ 1).baseChange ℚ
instance isIso_bcFst : IsIso ((projSys ℚ 1).bcFst ℚ) := by
  have : IsIso (spMap (algebraMap ℚ ℚ)) := by
    rw [show spMap (algebraMap ℚ ℚ) = 𝟙 _ from Spec.map_id _]
    infer_instance
  exact inferInstanceAs (IsIso (pullback.fst _ _))
end projTuple
end GlobalTheory.Adelic


