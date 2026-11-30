-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.gaussianInner_monomial_high
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:10:11.48506+00:00
-- url     : https://prove2.me/submissions/af2acabb-1918-45bf-af76-03b287a29741

import Definitions.hex_20.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaPolyTranslate
import Definitions.hex_98.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaIPZeroRight
import Theorems.hex_27.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_gaussianInner_zero_right
import Theorems.hex_b1.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_gaussianInner_monomial_orthogonal
import Theorems.hex_5d.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_I2_FPw_paPoly_mono
import Theorems.hex_99.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_add_left
import Theorems.hex_5d.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_conj_symm
import Theorems.hex_64.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_smul_left
import Theorems.hex_27.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_mem_paS
import Theorems.hex_73.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_I2_paMono_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution {q c : ℕ} (hq : 1 ≤ q) {m : ι →₀ ℕ} (hm : m ∉ paS c)
    {G : EuclideanSpace ℂ ι → ℂ} (hG : G ∈ paPoly c) : paIP q (paMono m) G = 0 := by
  have hmm : paMono m ∈ paPoly (ι := ι) (max c m.degree) :=
    paMono_mem (mem_paS.2 (le_max_right _ _))
  have hup : paPoly (ι := ι) c ≤ paPoly (max c m.degree) := paPoly_mono (le_max_left _ _)
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, hβ, rfl⟩ := hx
    exact gaussianInner_monomial_orthogonal q (by rintro rfl; exact hm hβ)
  | zero => exact gaussianInner_zero_right q _
  | add x y hx hy ihx ihy =>
    rw [gaussianInner_conj_symm q (x + y) (paMono m), gaussianInner_add_left hq (hup hx) (hup hy) hmm, map_add,
      ← gaussianInner_conj_symm, ← gaussianInner_conj_symm, ihx, ihy, add_zero]
  | smul r x hx ihx =>
    rw [gaussianInner_conj_symm q (r • x) (paMono m), gaussianInner_smul_left, map_mul, ← gaussianInner_conj_symm, ihx, mul_zero]
end ReciprocityTheory.ChartRestriction.G.I2.FPw
