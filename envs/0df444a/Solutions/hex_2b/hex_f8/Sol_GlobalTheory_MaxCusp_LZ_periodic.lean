-- Prove2me | solution 1 for GlobalTheory.MaxCusp.LZ_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:18:09.986018+00:00
-- url     : https://prove2.me/submissions/6de9d181-80f8-4fd1-bfdd-819641153070

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_fd.hex_7e.Thm_GlobalTheory_MaxCusp_exists_gamma
import Theorems.hex_bb.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_FD_DataX_exists_gamma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
variable (Y : DataX E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution (u : Fin d → Fin r → E) (hiso : ∀ i k, herm Y.Gm (u i) (u k) = 0)
    (hmem : ∀ i, u i ∈ Y.Λ) (la : Wt Y.Ψ r) (P : Frame Y.Ψ r → ℂ) (hP : Y.IsSec la P)
    (hχ : ∀ γ ∈ Y.Γ, (∀ v ∈ Y.Λ, ∃ y ∈ Y.Λ,
        Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (Y.g : E) • y) → Y.χ la γ = 1)
    (b : Y.Ψ → Fin d → Fin d → ℂ) (hb : b ∈ LZ Y.toData d Y.g) (x : Frame Y.Ψ r) (hx : x ∈ Y.dom) :
    P (Zb Y.toData u b x) = P x := by
  obtain ⟨γ, hγΓ, hγc, hmap⟩ := exists_gamma Y u hiso hmem b hb
  have e1 : Zb Y.toData u b x = lact γ x := funext fun τ => by
    show zmat Y.toData u b τ * mat x τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ
    rw [hmap]
  rw [e1, hP.2.2 γ hγΓ x hx, hχ γ hγΓ hγc, one_mul]
end GlobalTheory.MaxCusp
