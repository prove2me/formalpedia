-- Prove2me | Definitions.hex_36.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveGoodModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveGoodModel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:35.467803+00:00
-- url     : https://prove2.me/theorems/366861ce-23be-5965-b838-52d3f530c1cf
-- title:
--   Weil Eigen Bijective Good Model
-- statement:
--   Definitions and structural lemmas for Weil Eigen Bijective Good Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenBijectiveGoodModel.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_e6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneConstant
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_fb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverseStatement
import Definitions.hex_db.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenSurjectiveExtendsStatement
import Definitions.hex_93.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenInjectiveExtendsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
noncomputable section
namespace GlobalTheory.ModelAdmUnconditional
open Filter
open scoped Classical
end GlobalTheory.ModelAdmUnconditional


