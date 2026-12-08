-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth.scH_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:36.993475+00:00
-- url     : https://prove2.me/submissions/d311ce40-6d2d-4931-81e4-5737c92c0cc2

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin
open scoped TensorProduct Matrix ENNReal NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
variable {n : ℕ}
theorem solution (σ : E →ₐ[F] E) {t : Fv F v} (ht : t ≠ 0) (b : HermR (Fv F v) σ n) :
    (scH σ n ht b).1 = t • b.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold scH; first | rfl | simp_all | ring | omega | grind | aesop)
