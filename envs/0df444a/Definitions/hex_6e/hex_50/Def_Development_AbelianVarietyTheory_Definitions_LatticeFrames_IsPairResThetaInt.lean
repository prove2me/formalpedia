-- Prove2me | Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsPairResThetaInt
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsPairResThetaInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:01:33.300802+00:00
-- url     : https://prove2.me/theorems/6e503a00-757a-5f94-97a9-139e53bf559e
-- title:
--   Is Pair Res Theta Int
-- statement:
--   Definitions and structural lemmas for Is Pair Res Theta Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsPairResThetaInt.lean

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FirstTermWeak
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ConclusionZero
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_3f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthogonalSumAndHyperbolicSumSpaces
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_OrthSumSp_hypSp_sigOK
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_OrthSumSp_posSp_sigOK
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.OrthSumSp (posSp hypSp hypSumDec posSp_sigOK hypSp_sigOK)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RegSW.WeakModel
variable {D : D7}
def IsPairRes {S T' : HSp D} (ω' : GA D S × GA D T' →* Module.End ℂ (WO S T' → ℂ)) (m : Measure (GA D T'))
    (Ψ : WO S T' → ℂ) (B : GA D S → ℂ) : Prop :=
  ∃ (E : GA D T' → ℂ → ℂ) (c : ℂ → ℂ) (s₀ : ℂ) (σ : ℝ), (∀ s : ℂ, σ < s.re → ∀ g, ThetaPairConv ω' m Ψ (fun h => E h s) g) ∧
    ∀ g, ResidueAt (fun s => c s * thetaPair ω' m Ψ (fun h => E h s) g) s₀ (B g)
def Met (A T T' : HSp D) : Prop :=
  ∃ (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle)
    (ω : GA D (dblSp A) × GA D T →* Module.End ℂ (WO (dblSp A) T → ℂ))
    (ω' : GA D (dblSp A) × GA D T' →* Module.End ℂ (WO (dblSp A) T' → ℂ)) (a : GL (Fin A.rank) (AE D))
    (μ₀ : Measure (WO A T)) (𝓕₀ : Set (WO A T)) (m : Measure (GA D T')) (φ : WO (dblSp A) T → ℂ),
    IsWeilDatumO ψ (dblSp A) T 1 χ ω ∧ IsWeilDatumO ψ (dblSp A) T' 1 χ ω' ∧ m.IsHaarMeasure ∧ IsCovolOne (ratL T A) μ₀ 𝓕₀ ∧
    swSec A T ω μ₀ 𝓕₀ φ 1 = 1 ∧
    ∃ (Ψ : WO (dblSp A) T' → ℂ) (B : GA D (dblSp A) → ℂ), IsThetaFunO ψ (dblSp A) T' Ψ ∧ IsKFinVec ω' (Khat A a) Ψ ∧
      IsPairRes ω' m Ψ B ∧ EisCoeffAt A (flat A a (swSec A T ω μ₀ 𝓕₀ φ) (sZero A T)) (sZero A T) (-1) B
end GlobalTheory.RegSW.WeakModel
end


