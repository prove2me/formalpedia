-- Prove2me | Definitions.hex_e7.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalStabilizerProperty
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalStabilizerProperty
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:47:31.194059+00:00
-- url     : https://prove2.me/theorems/e76a963e-90cc-54f7-9159-2509851a94f8
-- title:
--   Unipotent Radical Stabilizer Property
-- statement:
--   Definitions and structural lemmas for Unipotent Radical Stabilizer Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalStabilizerProperty.lean

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.QKAvg
variable {D : D7} {B W : HSp D} {t : ℕ} (d : HypDec B W t)
end GlobalTheory.CompanionTheory.QKAvg


