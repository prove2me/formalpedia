-- Prove2me | solution 1 for ImpliedAmbiguity.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:08:37.893176+00:00
-- url     : https://prove2.me/submissions/c726fb23-1d54-42af-b16c-d83fd18a9dc0

import Mathlib
import Definitions.hex_17.hex_5c.Def_ImpliedAmbiguity_excessReturn
import Definitions.hex_b6.hex_27.Def_ImpliedAmbiguity_thetaBar
import Definitions.hex_9f.hex_ea.Def_ImpliedAmbiguity_vTheta
import Definitions.hex_e7.hex_4c.Def_ImpliedAmbiguity_sigmaMTheta
import Definitions.hex_99.hex_3f.Def_ImpliedAmbiguity_etaTheta

open Matrix

open ImpliedAmbiguity

/-- Hara & Honda, *Implied Ambiguity: Mean-Variance Efficiency and Pricing Errors*, working
paper (October 9, 2018; published version Management Science 2022, doi:10.1287/mnsc.2021.4097),
Theorem 3 (Construction of ambiguity), p.19: Let `Σ_R ∈ S^N_++`, `µ ∈ R^N`, `R_f ∈ R` and
`x ∈ R^N` with (14) `(µ − R_f1)ᵀx > 0`; let `θ > 0` with (16) `θ < θ̄` ((15)), and suppose
`v^θ ≠ 0` ((17)). Then, with `Σ^θ_M` and `η^θ` as in (18), (19): `0 ≤ Σ^θ_M ≤ Σ_R`, `η^θ > 0`, and
(22) `x = (1/θ)(Σ_R + η^θΣ^θ_M)⁻¹(µ − R_f1)`.

**Formalization Note.** `S^N_++` is `Matrix.PosDef` (symmetric positive definite). The Loewner
order `A ≤ B` ("B − A ∈ S^N_+", p.10) is `(B - A).PosSemidef`; `0 ≤ Σ^θ_M` is
`(sigmaMTheta …).PosSemidef`. Assets are indexed by `Fin N`; `µ − R_f1` is `excessReturn μ Rf`. The
inverse in (22) is Mathlib's matrix inverse. -/
theorem solution {N : ℕ} (SigmaR : Matrix (Fin N) (Fin N) ℝ) (hSigmaR : SigmaR.PosDef)
    (μ : Fin N → ℝ) (Rf : ℝ) (x : Fin N → ℝ)
    (h14 : 0 < excessReturn μ Rf ⬝ᵥ x)
    (θ : ℝ) (hθ : 0 < θ) (h16 : θ < thetaBar SigmaR (excessReturn μ Rf) x)
    (hv : vTheta SigmaR (excessReturn μ Rf) x θ ≠ 0) :
    (sigmaMTheta SigmaR (excessReturn μ Rf) x θ).PosSemidef ∧
    (SigmaR - sigmaMTheta SigmaR (excessReturn μ Rf) x θ).PosSemidef ∧
    0 < etaTheta SigmaR (excessReturn μ Rf) x θ ∧
    x = (1 / θ) • ((SigmaR + etaTheta SigmaR (excessReturn μ Rf) x θ •
          sigmaMTheta SigmaR (excessReturn μ Rf) x θ)⁻¹ *ᵥ excessReturn μ Rf) := by
            set c := excessReturn μ Rf with hc
            set v := vTheta SigmaR c x θ with hvdef
            have hdet : IsUnit SigmaR.det := (Matrix.isUnit_iff_isUnit_det _).mp hSigmaR.isUnit
            have hSinv : SigmaR *ᵥ (SigmaR⁻¹ *ᵥ c) = c := by
              rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
            have hs : SigmaR *ᵥ v = (1/θ) • c - SigmaR *ᵥ x := by
              rw [hvdef, vTheta, mulVec_sub, mulVec_smul, hSinv]
            have hT : SigmaRᵀ = SigmaR := by
              have := hSigmaR.isHermitian.eq
              rwa [conjTranspose_eq_transpose_of_trivial] at this
            have hsym : ∀ y z : Fin N → ℝ, y ⬝ᵥ (SigmaR *ᵥ z) = z ⬝ᵥ (SigmaR *ᵥ y) := by
              intro y z
              rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
            have hpos : ∀ y : Fin N → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (SigmaR *ᵥ y) := by
              intro y hy
              simpa using hSigmaR.dotProduct_mulVec_pos hy
            have hnn : ∀ y : Fin N → ℝ, 0 ≤ y ⬝ᵥ (SigmaR *ᵥ y) := by
              intro y
              simpa using hSigmaR.posSemidef.dotProduct_mulVec_nonneg y
            have ha : 0 < v ⬝ᵥ (SigmaR *ᵥ v) := hpos v hv
            have hx0 : x ≠ 0 := by
              rintro rfl
              simp at h14
            have hxSx : 0 < x ⬝ᵥ (SigmaR *ᵥ x) := hpos x hx0
            have hb : x ⬝ᵥ (SigmaR *ᵥ v) = (1/θ) * (c ⬝ᵥ x) - x ⬝ᵥ (SigmaR *ᵥ x) := by
              rw [hs, dotProduct_sub, dotProduct_smul, dotProduct_comm x c, smul_eq_mul]
            have hbpos : 0 < x ⬝ᵥ (SigmaR *ᵥ v) := by
              rw [hb]
              have h1 : θ * (x ⬝ᵥ (SigmaR *ᵥ x)) < c ⬝ᵥ x := by
                have := h16
                rw [thetaBar, lt_div_iff₀ hxSx] at this
                exact this
              have h2 : (1/θ) * (c ⬝ᵥ x) - x ⬝ᵥ (SigmaR *ᵥ x)
                  = (c ⬝ᵥ x - θ * (x ⬝ᵥ (SigmaR *ᵥ x))) / θ := by
                field_simp
              rw [h2]
              apply div_pos _ hθ
              linarith
            set s := SigmaR *ᵥ v with hsdef
            set a := v ⬝ᵥ s with hadef
            set b := x ⬝ᵥ s with hbdef
            have hM : sigmaMTheta SigmaR c x θ = (1 / a) • vecMulVec s s := by
              rw [sigmaMTheta]
            have hη : etaTheta SigmaR c x θ = a / b := by
              rw [etaTheta]
            have hvv : (vecMulVec s s).PosSemidef := by
              have := posSemidef_vecMulVec_self_star s
              simpa using this
            have hMpsd : (sigmaMTheta SigmaR c x θ).PosSemidef := by
              rw [hM]
              exact hvv.smul (by positivity)
            have hMy : ∀ y, vecMulVec s s *ᵥ y = (s ⬝ᵥ y) • s := by
              intro y
              rw [vecMulVec_mulVec, op_smul_eq_smul]
            refine ⟨hMpsd, ?_, ?_, ?_⟩
            · refine PosSemidef.of_dotProduct_mulVec_nonneg (hSigmaR.isHermitian.sub hMpsd.isHermitian) ?_
              intro y
              simp only [star_trivial]
              rw [hM, sub_mulVec, smul_mulVec, hMy, dotProduct_sub, dotProduct_smul, dotProduct_smul,
                smul_eq_mul, smul_eq_mul]
              -- y ⬝ s = v ⬝ S y
              have hys : y ⬝ᵥ s = v ⬝ᵥ (SigmaR *ᵥ y) := hsym y v
              have hsy : s ⬝ᵥ y = v ⬝ᵥ (SigmaR *ᵥ y) := by rw [dotProduct_comm]; exact hys
              rw [hys, hsy]
              set t := v ⬝ᵥ (SigmaR *ᵥ y)
              set q := y ⬝ᵥ (SigmaR *ᵥ y)
              have key : 0 ≤ a * (a * q - t * t) := by
                have hw := hnn (a • y - t • v)
                have e : (a • y - t • v) ⬝ᵥ (SigmaR *ᵥ (a • y - t • v)) = a * (a * q - t * t) := by
                  rw [mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
                    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct,
                    smul_dotProduct, smul_dotProduct, smul_dotProduct, hsym y v]
                  simp only [smul_eq_mul]
                  rw [← hsdef, ← hadef]
                  ring
                linarith
              have key2 : 0 ≤ a * q - t * t := by
                by_contra h
                have h' : a * q - t * t < 0 := lt_of_not_ge h
                nlinarith
              have : q - 1 / a * (t * t) = (a * q - t * t) / a := by field_simp
              rw [this]
              positivity
            · rw [hη]; exact div_pos ha hbpos
            · have hP : (SigmaR + etaTheta SigmaR c x θ • sigmaMTheta SigmaR c x θ).PosDef :=
                hSigmaR.add_posSemidef (hMpsd.smul (by rw [hη]; exact (div_pos ha hbpos).le))
              have hdet2 := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
              have hAx : (SigmaR + etaTheta SigmaR c x θ • sigmaMTheta SigmaR c x θ) *ᵥ x = (1/θ) • c := by
                rw [add_mulVec, smul_mulVec, hM, smul_mulVec, hMy, hη, smul_smul, smul_smul]
                have : s ⬝ᵥ x = b := dotProduct_comm _ _
                rw [this]
                have : a / b * (1 / a) * b = 1 := by field_simp
                rw [this, one_smul, hs]
                abel
              rw [← mulVec_smul, ← hAx, mulVec_mulVec, nonsing_inv_mul _ hdet2, one_mulVec]
