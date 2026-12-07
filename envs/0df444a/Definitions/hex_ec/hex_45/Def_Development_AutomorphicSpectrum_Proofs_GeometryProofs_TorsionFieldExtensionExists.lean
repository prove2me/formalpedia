-- Prove2me | Definitions.hex_ec.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionFieldExtensionExists
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionFieldExtensionExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:56.342395+00:00
-- url     : https://prove2.me/theorems/ec457145-675e-59ee-b196-4ec96c0904d2
-- title:
--   Torsion Field Extension Exists
-- statement:
--   Definitions and structural lemmas for Torsion Field Extension Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionFieldExtensionExists.lean

import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_7b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueLineBundleSectionStatement
import Definitions.hex_b5.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TheoremOfCubeSectionValueStatement
import Definitions.hex_f3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundlePullbackGeneratorStatement
import Definitions.hex_91.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtensionStatement
import Definitions.hex_9b.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesIdentityPowerRelationStatement
import Theorems.hex_3c.hex_94.Thm_GlobalTheory_T_finite_group_scheme_sum_extension
import Theorems.hex_4a.hex_da.Thm_GlobalTheory_T_line_bundle_pullback_generator
import Theorems.hex_3d.hex_54.Thm_GlobalTheory_T_theorem_of_cube_section_value
import Theorems.hex_69.hex_aa.Thm_GlobalTheory_T_torsion_value_line_bundle_section
import Theorems.hex_5f.hex_3e.Thm_GlobalTheory_T_values_identity_power_relation
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_ThetaAct_exists_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
alias torsVal_val := GlobalTheory.T.torsion_value_line_bundle_section
alias exists_lin := GlobalTheory.T.theorem_of_cube_section_value
alias exists_sec_of_gen := GlobalTheory.T.line_bundle_pullback_generator
alias exists_root_gen := GlobalTheory.T.finite_group_scheme_sum_extension
alias transl_algebra := GlobalTheory.T.values_identity_power_relation
end GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
end GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
end GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
end GlobalTheory.CompanionTheory.Ar.Sl.Transl


