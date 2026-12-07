-- Prove2me | solution 2 for BookProof.StrichartzWave.opL2_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:35.701173+00:00
-- url     : https://prove2.me/submissions/513660c5-7d3e-45de-9374-de8379c46661

-- Generated from ChapterWaveUnboundedPotential.lean — theorem BookProof.StrichartzWave.opL2_add
import Mathlib
import Definitions.hex_05.hex_65.Def_ChapterWaveUnboundedPotential
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.StrichartzWave



open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
theorem solution (T S : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)) : opL2 (T + S) = opL2 T + opL2 S := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
