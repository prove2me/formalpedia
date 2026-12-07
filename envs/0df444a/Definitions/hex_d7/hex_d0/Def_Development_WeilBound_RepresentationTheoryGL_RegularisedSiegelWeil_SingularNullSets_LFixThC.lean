-- Prove2me | Definitions.hex_d7.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixThC
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixThC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:15:47.868427+00:00
-- url     : https://prove2.me/theorems/d7d03bf9-6a3b-555b-b159-99dab9685dfe
-- title:
--   LFix Th C
-- statement:
--   Definitions and structural lemmas for LFix Th C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixThC.lean

import Definitions.hex_ae.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixThB
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocal
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
namespace PositivityTheory.Rg.Rsw.L.LFixTh
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open PositivityTheory.Rg.Rsw.L
variable {D : D7} {ρ p n : ℕ}
instance finDim (D : D7) : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
structure GoodPl (χ : (AE D)ˣ →* Circle) (b₀ : HermE D ρ) (v : Pl D) : Prop where
  good : LFixW.IsGood D.host.F D.host.E v
  unr : ∀ u ∈ GlobalTheory.ThK.unitsAt D.host.E v, χ u = 1
  bint : ∀ i j, inclR (Fv D.host.F v) (b₀.1 i j) ∈ intLoc D.host.F D.host.E v
end PositivityTheory.Rg.Rsw.L.LFixTh
end


