-- Prove2me | Definitions.hex_14.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisRepresentationAdmitted
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisRepresentationAdmitted
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:23.822612+00:00
-- url     : https://prove2.me/theorems/148a385f-90b3-5974-a251-1c367927351c
-- title:
--   Galois Representation Admitted
-- statement:
--   Definitions and structural lemmas for Galois Representation Admitted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisRepresentationAdmitted.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GalRepRankTwo
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_1d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfCharOfCharOfHasInfQ
import Definitions.hex_f4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharCompatibilities
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.HeckeAlg
open GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end GlobalTheory.CompanionTheory.HeckeAlg
namespace GlobalTheory.CompanionTheory.RankOneGal
open GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.TripleGal GlobalTheory.Pst GlobalTheory.GalOfCusp
open Formalism.BasicNotions.Loc Neutral.B1
section Char
variable {E Ω : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {l : ℕ} [Fact l.Prime]
end Char
end GlobalTheory.CompanionTheory.RankOneGal
namespace GlobalTheory.CompanionTheory.RankOneGal
open GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.TripleGal GlobalTheory.Pst GlobalTheory.GalOfCusp
open Formalism.BasicNotions.Loc
end GlobalTheory.CompanionTheory.RankOneGal
end


