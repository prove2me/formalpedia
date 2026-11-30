-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.log_sizeQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:20:43.641052+00:00
-- url     : https://prove2.me/submissions/282cbb8b-8f14-4cfc-98de-b4727d6f7849

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_85.hex_f8.Thm_GlobalTheory_Count_PerpStep_htQ_eq
import Theorems.hex_13.hex_58.Thm_GlobalTheory_Count_PerpStep_sat_mono
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_88.hex_6f.Thm_Formalism_HN_sizeMu_finrank_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
  [DecidableEq ι] (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) {A N S : Submodule (𝓞 K) V} (hA : A.FG)
    (hS : IsSat (Formalism.HermitianLatticesTheory.realize b X) A S) (h1 : S < N) (h2 : N ≤ A) :
    sizeQ b X N S = Real.exp ((nd b X S - nd b X N) /
      ((rk (Formalism.HermitianLatticesTheory.realize b X) N : ℝ) - rk (Formalism.HermitianLatticesTheory.realize b X) S)) := by
  have hN := Submodule.FG.of_le hA h2
  obtain ⟨-, r, -⟩ := plLat K V ι b X hX N hN
  obtain ⟨-, r', -⟩ := plLat K V ι b X hX S (Submodule.FG.of_le hA hS.1)
  unfold sizeQ
  rw [htQ_eq b X hX N S hN (sat_mono b X hS h1.le h2), ← Real.exp_mul, r, r', sizeMu_finrank_eq K]
  congr 1
  push_cast
  rw [mul_one_div]
  congr 1
  ring
end GlobalTheory.Count.PerpStep
