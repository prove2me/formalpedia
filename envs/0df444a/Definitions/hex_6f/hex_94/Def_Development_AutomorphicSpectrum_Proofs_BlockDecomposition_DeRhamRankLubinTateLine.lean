-- Prove2me | Definitions.hex_6f.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLine
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:26.793601+00:00
-- url     : https://prove2.me/theorems/6f940f01-a23a-5a38-9be2-22fdb2dd4ca0
-- title:
--   De Rham Rank Lubin Tate Line
-- statement:
--   Definitions and structural lemmas for De Rham Rank Lubin Tate Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeRhamRankLubinTateLine.lean

import Mathlib
import Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
namespace GlobalTheory.CompanionTheory.LTRead
open Module TensorProduct GlobalTheory.CompanionTheory.DeRhamChar
variable {l : ℕ} [Fact l.Prime]
section Coord
variable (P : LocPrime l) (K LL : FinExt l)
variable {K LL}
def gc (g : ↥(GK K)) (σ : ↥LL.1 →ₐ[ℚ_[l]] Om l) : ↥LL.1 →ₐ[ℚ_[l]] Om l :=
  ((g : GQ l) : Om l →ₐ[ℚ_[l]] Om l).comp σ
end Coord
section Line
variable (P : LocPrime l) {K LL : FinExt l}
def genCoord (ψ : ↥(GK K) →* (↥LL.1)ˣ) (σ₀ : ↥LL.1 →ₐ[ℚ_[l]] Om l) (u : P.R.BdR)
    (σ : ↥LL.1 →ₐ[ℚ_[l]] Om l) : P.R.BdR :=
  if h : ∃ g : ↥(GK K), gc g σ₀ = σ then
    algebraMap (Om l) P.R.BdR (σ ((ψ h.choose : (↥LL.1)ˣ) : ↥LL.1)) * P.actQdR (h.choose : GQ l) u
  else 0
end Line
end GlobalTheory.CompanionTheory.LTRead


