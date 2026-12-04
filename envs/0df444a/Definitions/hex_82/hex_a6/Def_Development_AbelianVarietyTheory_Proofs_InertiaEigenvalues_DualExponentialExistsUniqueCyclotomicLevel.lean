-- Prove2me | Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:00:00.938199+00:00
-- url     : https://prove2.me/theorems/82a6d2a4-58a2-5232-b8bd-436de468e3b2
-- title:
--   Dual Exponential Exists Unique Cyclotomic Level
-- statement:
--   Definitions and structural lemmas for Dual Exponential Exists Unique Cyclotomic Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualExponentialExistsUniqueCyclotomicLevel.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_2a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinfStatement
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_fe.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodDataStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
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
namespace GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
section Orbit
variable (AI : LocAinf l P)
end Orbit
section Filt
abbrev Fl (P : LocPrime l) (a : ℤ) := (P.PD (botExt l)).Fil a
abbrev tt (P : LocPrime l) : P.R.BdR := P.ιB P.tB
abbrev qB (P : LocPrime l) : ℚ_[l] →+* P.R.BdR := algebraMap ℚ_[l] P.R.BdR
abbrev qC (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* PadicComplex l := algebraMap ℚ_[l] (PadicComplex l)
variable {AI : LocAinf l P} (J : ThetaL P AI)
include J
end Filt
section Small
variable (AI : LocAinf l P)
def Small (n k : ℕ) (x : P.R.BdR) : Prop :=
  ∃ a : Ainf l, x - (l : P.R.BdR) ^ k * P.ιB (AI.ιA a) ∈ Fl P n
variable {AI}
variable (T : LocTied l P AI)
include T
variable (J : ThetaL P AI)
include J
end Small
section Coh
variable {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
  (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) {s : ℕ} (hs : Lev l s)
include ha hχ hs
end Coh
section Main
variable {AI : LocAinf l P} (T : LocTied l P AI) (J : ThetaL P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s)
abbrev cB (P : LocPrime l) (j : ℤ) (σ : GQ l) : P.R.BdR := qB P ((P.χQ σ ^ j : ℚ_[l]ˣ) : ℚ_[l])
end Main
end GlobalTheory.ExpDef


