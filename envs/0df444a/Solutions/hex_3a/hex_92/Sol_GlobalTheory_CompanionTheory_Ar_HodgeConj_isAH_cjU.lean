-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.isAH_cjU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:36.222801+00:00
-- url     : https://prove2.me/submissions/8f522354-49a5-439f-9eba-5e48c4663b16

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
import Theorems.hex_19.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_form_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution (u : HolUnif A L g) {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (h : u.IsAH Hm χ) :
    (cjU u).IsAH (Hm.map (starRingEnd ℂ)) (fun l => starRingEnd ℂ (χ ⟨star l.1, l.2⟩)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun z hz => ?_, fun l => ?_, fun l i z hz => ?_⟩
  · simp only [Matrix.map_apply, RCLike.star_def]
    rw [← h1.apply i j]
    simp
  · rw [form_conj, Complex.conj_re]
    exact h2 _ (by simpa using hz)
  · rw [RCLike.norm_conj]
    exact h3 _
  · have e := h4 ⟨star l.1, l.2⟩ i (star z) (top_le_pc.1 hz)
    show starRingEnd ℂ (u.fr i (star z)) = starRingEnd ℂ (χ ⟨star l.1, l.2⟩) * _ *
      starRingEnd ℂ (u.fr i (star (z + l.1)))
    rw [e, star_add, map_mul, map_mul, ← Complex.exp_conj, form_conj, form_conj]
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_div₀, Complex.conj_ofNat,
      star_star]
end GlobalTheory.CompanionTheory.Ar.HodgeConj
