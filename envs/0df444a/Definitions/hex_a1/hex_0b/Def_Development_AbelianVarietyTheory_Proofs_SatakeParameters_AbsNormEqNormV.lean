-- Prove2me | Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqNormV
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqNormV
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:03:14.324638+00:00
-- url     : https://prove2.me/theorems/a10b1bfb-7233-5420-8970-d19de1b7f6be
-- title:
--   Abs Norm Eq Norm V
-- statement:
--   Definitions and structural lemmas for Abs Norm Eq Norm V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsNormEqNormV.lean

import Mathlib
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoTame
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
namespace GlobalTheory.LiftAbsPow
open GlobalTheory.CuspRep.InfType
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
end GlobalTheory.LiftAbsPow
namespace GlobalTheory.LiftAbsPow
open GlobalTheory.CuspRep.InfType GlobalTheory.HeckeGal.Model
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
end GlobalTheory.LiftAbsPow
namespace GlobalTheory.LiftAbsPow
open GlobalTheory.CuspRep.InfType GlobalTheory.HeckeGal.Model
end GlobalTheory.LiftAbsPow


