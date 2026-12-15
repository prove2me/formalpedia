-- Prove2me | Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
-- name    : Young_Carleson_MeasureTheory_Integral_Periodic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:08.116475+00:00
-- url     : https://prove2.me/theorems/bd83ccea-38be-58a1-bbcf-66012271361b
-- title:
--   Carleson project: MeasureTheory.Integral.Periodic
-- statement:
--   Definitions and instances from the Carleson formalisation project (https://github.com/fpvandoorn/carleson, Apache 2.0, commit d72f761), file `MeasureTheory.Integral.Periodic`, vendored as a dependency of Young's convolution inequality.
--
--   This bundle declares:
--
--   - `AddCircle.noAtoms_volume`
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/MeasureTheory/Integral/Periodic.lean

import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

section

-- Upstreaming status: looks nice and clean
-- First lemmas augment mathlib ones (or replace some proofs),
-- remaining ones are new (and can perhaps be a new file indeed).

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral

open scoped MeasureTheory NNReal ENNReal

open scoped Convolution

section AE

variable (T : ℝ) [hT : Fact (0 < T)]

instance AddCircle.noAtoms_volume : NullSingletonClass (volume : Measure (AddCircle T)) where
  measure_singleton x := by simpa [hT.out.le] using AddCircle.volume_closedBall T (x := x) 0

variable {B : Type*} {T a : ℝ} [hT : Fact (0 < T)] (f : ℝ → B)



end AE

namespace AddCircle

variable (T : ℝ) [hT : Fact (0 < T)]

-- Add before `measurableEquivIoc`




-- Replacement for existing proof of `measurableEquivIoc` now that the proof of `measurable_toFun`
-- is extracted as a separate lemma. The name is primed here only to avoid a collision.


-- Replacement for existing proof of `measurableEquivIco` now that the proof of `measurable_toFun`
-- is extracted as a separate lemma. The name is primed here only to avoid a collision.


variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}



end AddCircle


namespace MeasureTheory

open AddCircle

variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}













end MeasureTheory


namespace AddCircle

section Convolution

variable {𝕜 E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] (L : E →L[𝕜] E' →L[𝕜] F) {f : ℝ → E} {g : ℝ → E'}

variable {T : ℝ} [hT : Fact (0 < T)] (a : ℝ)





end Convolution

section eLpNorm

variable {𝕜 B : Type*} [NormedAddCommGroup B]

variable (T : ℝ) [hT : Fact (0 < T)] (a a' : ℝ) {f : ℝ → B} (hf : AEStronglyMeasurable f)
include hf

















end eLpNorm

end AddCircle


