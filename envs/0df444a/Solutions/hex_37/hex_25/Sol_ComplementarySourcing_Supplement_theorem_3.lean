-- Prove2me | solution 1 for ComplementarySourcing.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:33:20.41949+00:00
-- url     : https://prove2.me/submissions/0b54bcb4-af9d-47c9-9e95-bbd47bfd6416

import Mathlib
import Definitions.hex_99.hex_5c.Def_ComplementarySourcing_StackelbergGame_IsEquilibrium
import Definitions.hex_ad.hex_46.Def_ComplementarySourcing_Supplement_FixedPriceM_game
import Definitions.hex_7d.hex_53.Def_ComplementarySourcing_Supplement_FixedPriceS_game
import Definitions.hex_a4.hex_0d.Def_ComplementarySourcing_Supplement_expectedSupplierProfit
import Definitions.hex_28.hex_58.Def_ComplementarySourcing_Supplement_expectedManufacturerProfit

open ComplementarySourcing
open ComplementarySourcing.Supplement

/-- **Theorem 3** (First Mover Disadvantage: Fixed Wholesale Price). Let `ϵ` be Bernoulli on
`{0, ϵ₁}` with `Prob(ϵ = ϵ₁) = p₁`, and let the wholesale price `w ∈ [0, r]` be fixed.
1. If `ϵ₁ ≤ rµ/2` and `ϵ₁/µ ≤ w ≤ r − ϵ₁/µ`, the first-mover disadvantage is reversed.
2. Suppose `ϵ₁ > rµ/2` and `w = r/2`.
   (a) If `αrµ√p₁ ≥ 2`, it is reversed.
   (b) If `√2 ≤ αrµ√p₁ < 2` and `ϵ₁ < rµ(2 + 2√p₁ − αrµp₁)/(2 − αrµ√p₁)²`, it is reversed.
   (c) If `√2 ≤ αrµ√p₁ < 2` and `ϵ₁ ≥ rµ(2 + 2√p₁ − αrµp₁)/(2 − αrµ√p₁)²`, it is preserved.
"Reversed" is `π^M_m > π^S_m ∧ π^S_s > π^M_s`, "preserved" `π^M_m ≤ π^S_m ∧ π^S_s ≤ π^M_s`.
Wang, Yin, Chen, Webster, *Investment Efforts Under Complementary Sourcing*, SSRN 3592730
(PDF of March 1, 2022), Theorem 3, p.18 (PDF 18); proof pp.A11–A12 (PDF 39–40).

**Formalization Note.** The law is `ϵ = ![ϵ₁, 0]` with `p = ![p₁, 1 − p₁]`; the conclusion holds for
every equilibrium `(sM, xM)` of Model (M) and `(sS, xS)` of Model (S). `0 < ϵ₁` (the support
`{0, ϵ₁ = 2ϵ₀}` has two points, `ϵ₀ > 0`) and `0 < p₁ ≤ 1` are readings of the setting: at
`ϵ₁ = 0` or `p₁ = 0` every profit is `0` and part 1's strict reversal fails. -/
theorem solution {μ α r w ε₁ p₁ xM xS : ℝ} {sM sS : ℝ → Fin 2 → ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hε₁ : 0 < ε₁) (hp₁ : 0 < p₁) (hp₁' : p₁ ≤ 1)
    (hw₀ : 0 ≤ w) (hwr : w ≤ r)
    (hM : (Supplement.FixedPriceM.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).IsEquilibrium sM xM)
    (hS : (Supplement.FixedPriceS.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).IsEquilibrium sS xS) :
    (ε₁ ≤ r * μ / 2 → ε₁ / μ ≤ w → w ≤ r - ε₁ / μ →
      (Supplement.FixedPriceM.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xM (sM xM) >
          Supplement.expectedManufacturerProfit μ α r xS w ![ε₁, 0] ![p₁, 1 - p₁] (sS xS) ∧
        (Supplement.FixedPriceS.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xS (sS xS) >
          Supplement.expectedSupplierProfit μ α xM w ![ε₁, 0] ![p₁, 1 - p₁] (sM xM)) ∧
    (r * μ / 2 < ε₁ → w = r / 2 →
      (2 ≤ α * r * μ * Real.sqrt p₁ →
        (Supplement.FixedPriceM.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xM (sM xM) >
            Supplement.expectedManufacturerProfit μ α r xS w ![ε₁, 0] ![p₁, 1 - p₁] (sS xS) ∧
          (Supplement.FixedPriceS.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xS (sS xS) >
            Supplement.expectedSupplierProfit μ α xM w ![ε₁, 0] ![p₁, 1 - p₁] (sM xM)) ∧
      (Real.sqrt 2 ≤ α * r * μ * Real.sqrt p₁ → α * r * μ * Real.sqrt p₁ < 2 →
        ε₁ < r * μ * (2 + 2 * Real.sqrt p₁ - α * r * μ * p₁) /
            (2 - α * r * μ * Real.sqrt p₁) ^ 2 →
        (Supplement.FixedPriceM.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xM (sM xM) >
            Supplement.expectedManufacturerProfit μ α r xS w ![ε₁, 0] ![p₁, 1 - p₁] (sS xS) ∧
          (Supplement.FixedPriceS.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xS (sS xS) >
            Supplement.expectedSupplierProfit μ α xM w ![ε₁, 0] ![p₁, 1 - p₁] (sM xM)) ∧
      (Real.sqrt 2 ≤ α * r * μ * Real.sqrt p₁ → α * r * μ * Real.sqrt p₁ < 2 →
        r * μ * (2 + 2 * Real.sqrt p₁ - α * r * μ * p₁) /
            (2 - α * r * μ * Real.sqrt p₁) ^ 2 ≤ ε₁ →
        (Supplement.FixedPriceM.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xM (sM xM) ≤
            Supplement.expectedManufacturerProfit μ α r xS w ![ε₁, 0] ![p₁, 1 - p₁] (sS xS) ∧
          (Supplement.FixedPriceS.game μ α r w ![ε₁, 0] ![p₁, 1 - p₁]).leaderPayoff xS (sS xS) ≤
            Supplement.expectedSupplierProfit μ α xM w ![ε₁, 0] ![p₁, 1 - p₁] (sM xM))) := by
              set_option maxHeartbeats 4000000 in
              (
              obtain ⟨hMF, hMx, hMopt⟩ := hM
              obtain ⟨hSF, hSx, hSopt⟩ := hS
              simp only [StackelbergGame.IsFollowerStrategy, IsBestResponse, Supplement.FixedPriceM.game,
                Supplement.FixedPriceS.game, Set.mem_Ici, Set.mem_univ, forall_const] at hMF hMx hMopt hSF hSx hSopt
              simp only [Supplement.FixedPriceM.game, Supplement.FixedPriceS.game, Supplement.expectedManufacturerProfit,
                Supplement.expectedSupplierProfit, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                supplierStageProfit, manufacturerStageProfit, demand] at hMopt hSopt ⊢
              have BR : ∀ (m e t y : ℝ), 0 ≤ m → 0 < e → 0 ≤ t → 0 ≤ y →
                  (∀ y', 0 ≤ y' → m * min (t + y' * (1 + α*t)) e - 1/2*y'^2 ≤ m * min (t + y*(1+α*t)) e - 1/2*y^2) →
                  (min (t + y*(1+α*t)) e = min (t + m*(1+α*t)^2) e) ∧
                  (t + m*(1+α*t)^2 ≤ e → y = m*(1+α*t)) ∧
                  (e ≤ t + m*(1+α*t)^2 → t < e → t + y*(1+α*t) = e) := by
                intro m e t y hm he ht hy h
                have hk : 1 ≤ 1 + α*t := by linarith [mul_nonneg hα ht]
                set k := 1 + α*t with hk_def
                have c2 : t + m*k^2 ≤ e → y = m*k := by
                  intro hle
                  have h1 := h (m*k) (mul_nonneg hm (by linarith))
                  have e1 : min (t + m*k*k) e = t + m*k*k := min_eq_left (by linarith)
                  have e2 : min (t + y*k) e ≤ t + y*k := min_le_left _ _
                  rw [e1] at h1
                  have : m * min (t + y*k) e ≤ m*(t+y*k) := mul_le_mul_of_nonneg_left e2 hm
                  have hsq : (y - m*k)^2 ≤ 0 := by linarith
                  have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
                  linarith
                have c3a : e ≤ t → y = 0 := by
                  intro hle
                  have h1 := h 0 le_rfl
                  simp only [zero_mul, add_zero] at h1
                  rw [min_eq_right hle] at h1
                  have : m * min (t + y*k) e ≤ m*e := mul_le_mul_of_nonneg_left (min_le_right _ _) hm
                  have hsq : y^2 ≤ 0 := by linarith
                  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
                have c3 : e ≤ t + m*k^2 → t < e → t + y*k = e := by
                  intro hle hlt
                  obtain ⟨z, hz⟩ : ∃ z, z = (e - t)/k := ⟨_, rfl⟩
                  have hk0 : 0 < k := by linarith
                  have hzk : z * k = e - t := by rw [hz]; field_simp
                  have hz0 : 0 < z := by rw [hz]; apply div_pos <;> linarith
                  have hzm : z ≤ m*k := le_of_mul_le_mul_right (by linarith) hk0
                  have hmz : m*(z*k) = m*(e-t) := by rw [hzk]
                  have h1 := h z hz0.le
                  rw [show t + z*k = e by linarith, min_self] at h1
                  rcases lt_trichotomy (t + y*k) e with hlt' | heq | hgt
                  · exfalso
                    rw [min_eq_left hlt'.le] at h1
                    have hyz : y < z := lt_of_mul_lt_mul_right (by linarith) hk0.le
                    linarith [mul_pos (sub_pos.2 hyz) (sub_pos.2 hyz), mul_nonneg (sub_pos.2 hyz).le (sub_nonneg.2 hzm)]
                  · exact heq
                  · exfalso
                    rw [min_eq_right hgt.le] at h1
                    have hyz : z < y := lt_of_mul_lt_mul_right (by linarith) hk0.le
                    linarith [mul_pos (sub_pos.2 hyz) (by linarith : 0 < y + z)]
                refine ⟨?_, c2, c3⟩
                rcases le_or_gt (t + m*k^2) e with hle | hlt
                · rw [c2 hle]; ring_nf
                · rcases le_or_gt e t with het | het
                  · rw [c3a het, min_eq_right (by linarith), min_eq_right (by linarith)]
                  · rw [c3 hlt.le het, min_self, min_eq_right hlt.le]
              have BR0 : ∀ (m t y : ℝ), 0 ≤ t → 0 ≤ y →
                  (∀ y', 0 ≤ y' → m * min (t + y' * (1 + α*t)) 0 - 1/2*y'^2 ≤ m * min (t + y*(1+α*t)) 0 - 1/2*y^2) → y = 0 := by
                intro m t y ht hy h
                have hk : 0 ≤ y*(1+α*t) := mul_nonneg hy (by linarith [mul_nonneg hα ht])
                have h1 := h 0 le_rfl
                rw [min_eq_right (by linarith), min_eq_right (by linarith)] at h1
                have hsq : y^2 ≤ 0 := by linarith
                exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
              have Mfact : ∀ x, 0 ≤ x → 0 ≤ sM x 0 ∧ sM x 1 = 0 ∧
                  min (x + sM x 0 + α*x*sM x 0) ε₁ = min (x + w*μ*(1+α*x)^2) ε₁ ∧
                  (x + w*μ*(1+α*x)^2 ≤ ε₁ → sM x 0 = w*μ*(1+α*x)) ∧
                  (ε₁ ≤ x + w*μ*(1+α*x)^2 → x < ε₁ → x + sM x 0 + α*x*sM x 0 = ε₁) := by
                intro x hx
                obtain ⟨h0n, h0⟩ := hMF x hx 0
                obtain ⟨h1n, h1⟩ := hMF x hx 1
                have key : ∀ e y, supplierStageProfit μ α x w e y = (w*μ) * min (x + y*(1+α*x)) e - 1/2*y^2 := by
                  intro e y; simp only [supplierStageProfit, demand]; rw [show x + y + α*x*y = x + y*(1+α*x) by ring]; ring
                have A := BR (w*μ) ε₁ x (sM x 0) (by positivity) hε₁ hx h0n (fun y' hy' => by
                  have := h0 y' hy'; simp only [Matrix.cons_val_zero] at this; rw [key, key] at this; exact this)
                have B := BR0 (w*μ) x (sM x 1) hx h1n (fun y' hy' => by
                  have := h1 y' hy'; simp only [Matrix.cons_val_one, Matrix.head_cons] at this; rw [key, key] at this; exact this)
                have e1 : x + sM x 0 + α*x*sM x 0 = x + sM x 0 * (1+α*x) := by ring
                refine ⟨h0n, B, ?_, A.2.1, ?_⟩
                · rw [e1]; exact A.1
                · intro h h'; rw [e1]; exact A.2.2 h h'
              have Sfact : ∀ x, 0 ≤ x → 0 ≤ sS x 0 ∧ sS x 1 = 0 ∧
                  min (sS x 0 + x + α*sS x 0*x) ε₁ = min (x + (r-w)*μ*(1+α*x)^2) ε₁ ∧
                  (x + (r-w)*μ*(1+α*x)^2 ≤ ε₁ → sS x 0 = (r-w)*μ*(1+α*x)) ∧
                  (ε₁ ≤ x + (r-w)*μ*(1+α*x)^2 → x < ε₁ → sS x 0 + x + α*sS x 0*x = ε₁) := by
                intro x hx
                obtain ⟨h0n, h0⟩ := hSF x hx 0
                obtain ⟨h1n, h1⟩ := hSF x hx 1
                have key : ∀ e y, manufacturerStageProfit μ α r x w e y = ((r-w)*μ) * min (x + y*(1+α*x)) e - 1/2*y^2 := by
                  intro e y; simp only [manufacturerStageProfit, demand]; rw [show y + x + α*y*x = x + y*(1+α*x) by ring]; ring
                have hrw : 0 ≤ (r-w)*μ := mul_nonneg (by linarith) hμ.le
                have A := BR ((r-w)*μ) ε₁ x (sS x 0) hrw hε₁ hx h0n (fun y' hy' => by
                  have := h0 y' hy'; simp only [Matrix.cons_val_zero] at this; rw [key, key] at this; exact this)
                have B := BR0 ((r-w)*μ) x (sS x 1) hx h1n (fun y' hy' => by
                  have := h1 y' hy'; simp only [Matrix.cons_val_one, Matrix.head_cons] at this; rw [key, key] at this; exact this)
                have e1 : sS x 0 + x + α*sS x 0*x = x + sS x 0 * (1+α*x) := by ring
                refine ⟨h0n, B, ?_, A.2.1, ?_⟩
                · rw [e1]; exact A.1
                · intro h h'; rw [e1]; exact A.2.2 h h'
              have hLM : ∀ x, 0 ≤ x → (r - w) * (p₁ * (μ * min (x + sM x 0 + α * x * sM x 0) ε₁) +
                  (1 - p₁) * (μ * min (x + sM x 1 + α * x * sM x 1) 0)) - 1 / 2 * x ^ 2
                  = (r-w)*μ*p₁ * min (x + w*μ*(1+α*x)^2) ε₁ - 1/2*x^2 := by
                intro x hx
                obtain ⟨-, h1, h2, -⟩ := Mfact x hx
                rw [h1, h2, show min (x + 0 + α*x*0) 0 = 0 from min_eq_right (by linarith)]; ring
              have hLS : ∀ x, 0 ≤ x → w * (p₁ * (μ * min (sS x 0 + x + α * sS x 0 * x) ε₁) +
                  (1 - p₁) * (μ * min (sS x 1 + x + α * sS x 1 * x) 0)) - 1 / 2 * x ^ 2
                  = w*μ*p₁ * min (x + (r-w)*μ*(1+α*x)^2) ε₁ - 1/2*x^2 := by
                intro x hx
                obtain ⟨-, h1, h2, -⟩ := Sfact x hx
                rw [h1, h2, show min (0 + x + α*0*x) 0 = 0 from min_eq_right (by linarith)]; ring
              have hFM : p₁ * (w * (μ * min (xM + sM xM 0 + α * xM * sM xM 0) ε₁) - 1 / 2 * sM xM 0 ^ 2) +
                  (1 - p₁) * (w * (μ * min (xM + sM xM 1 + α * xM * sM xM 1) 0) - 1 / 2 * sM xM 1 ^ 2)
                  = p₁ * (w*μ*min (xM + w*μ*(1+α*xM)^2) ε₁ - 1/2 * sM xM 0 ^ 2) := by
                obtain ⟨-, h1, h2, -⟩ := Mfact xM hMx
                rw [h1, h2, show min (xM + 0 + α*xM*0) 0 = 0 from min_eq_right (by linarith)]; ring
              have hFS : p₁ * ((r - w) * (μ * min (sS xS 0 + xS + α * sS xS 0 * xS) ε₁) - 1 / 2 * sS xS 0 ^ 2) +
                  (1 - p₁) * ((r - w) * (μ * min (sS xS 1 + xS + α * sS xS 1 * xS) 0) - 1 / 2 * sS xS 1 ^ 2)
                  = p₁ * ((r-w)*μ*min (xS + (r-w)*μ*(1+α*xS)^2) ε₁ - 1/2 * sS xS 0 ^ 2) := by
                obtain ⟨-, h1, h2, -⟩ := Sfact xS hSx
                rw [h1, h2, show min (0 + xS + α*0*xS) 0 = 0 from min_eq_right (by linarith)]; ring
              have optM : ∀ x, 0 ≤ x → (r-w)*μ*p₁ * min (x + w*μ*(1+α*x)^2) ε₁ - 1/2*x^2 ≤
                  (r-w)*μ*p₁ * min (xM + w*μ*(1+α*xM)^2) ε₁ - 1/2*xM^2 := fun x hx => by
                have := hMopt x hx; rwa [hLM x hx, hLM xM hMx] at this
              have optS : ∀ x, 0 ≤ x → w*μ*p₁ * min (x + (r-w)*μ*(1+α*x)^2) ε₁ - 1/2*x^2 ≤
                  w*μ*p₁ * min (xS + (r-w)*μ*(1+α*xS)^2) ε₁ - 1/2*xS^2 := fun x hx => by
                have := hSopt x hx; rwa [hLS x hx, hLS xS hSx] at this
              rw [hLM xM hMx, hLS xS hSx, hFM, hFS]
              refine ⟨?_, ?_⟩
              · intro h1 h2 h3
                have ha : ε₁ ≤ w*μ := by rwa [div_le_iff₀ hμ] at h2
                have hb : ε₁ ≤ (r-w)*μ := by
                  have : ε₁/μ ≤ r - w := by linarith
                  rwa [div_le_iff₀ hμ] at this
                have m0a : min (0 + w*μ*(1+α*0)^2) ε₁ = ε₁ := min_eq_right (by simp; linarith)
                have m0b : min (0 + (r-w)*μ*(1+α*0)^2) ε₁ = ε₁ := min_eq_right (by simp; linarith)
                have hc1 : 0 ≤ (r-w)*μ*p₁ := mul_nonneg (mul_nonneg (by linarith) hμ.le) hp₁.le
                have hc2 : 0 ≤ w*μ*p₁ := by positivity
                have hxM : xM = 0 := by
                  have h := optM 0 le_rfl
                  rw [m0a] at h
                  have : (r-w)*μ*p₁ * min (xM + w*μ*(1+α*xM)^2) ε₁ ≤ (r-w)*μ*p₁ * ε₁ :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) hc1
                  have hsq : xM^2 ≤ 0 := by linarith
                  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
                have hxS : xS = 0 := by
                  have h := optS 0 le_rfl
                  rw [m0b] at h
                  have : w*μ*p₁ * min (xS + (r-w)*μ*(1+α*xS)^2) ε₁ ≤ w*μ*p₁ * ε₁ :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) hc2
                  have hsq : xS^2 ≤ 0 := by linarith
                  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
                subst hxM hxS
                have hyM : sM 0 0 = ε₁ := by
                  have := (Mfact 0 le_rfl).2.2.2.2 (by simp; linarith) hε₁
                  linarith
                have hyS : sS 0 0 = ε₁ := by
                  have := (Sfact 0 le_rfl).2.2.2.2 (by simp; linarith) hε₁
                  linarith
                rw [m0a, m0b, hyM, hyS]
                constructor <;> linarith [mul_pos hp₁ (mul_pos hε₁ hε₁)]
              · intro h1 h2
                obtain ⟨c, hc⟩ : ∃ c, c = r*μ/2 := ⟨_, rfl⟩
                have hwμ : w*μ = c := by rw [hc, h2]; ring
                have hrwμ : (r-w)*μ = c := by rw [hc, h2]; ring
                have hyM := (Mfact xM hMx).2.2.2.1
                have hyS := (Sfact xS hSx).2.2.2.1
                rw [hwμ] at optM hyM
                rw [hrwμ] at optS hyS
                rw [hrwμ] at optM
                rw [hwμ] at optS
                rw [hwμ, hrwμ]
                have hc1 : c < ε₁ := by rw [hc]; exact h1
                have hc0 : 0 ≤ c := by rw [hc]; have : 0 ≤ r := by linarith
                                       positivity
                obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt p₁ := ⟨_, rfl⟩
                have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hp₁
                have hss : s^2 = p₁ := by rw [hs]; exact Real.sq_sqrt hp₁.le
                rw [← hs]
                obtain ⟨β, hβdef⟩ : ∃ β, β = α*c*s := ⟨_, rfl⟩
                have e1 : α * r * μ * s = 2*β := by rw [hβdef, hc]; ring
                have e2 : α * r * μ * p₁ = 2*β*s := by rw [hβdef, hc, ← hss]; ring
                have e3 : r * μ = 2*c := by rw [hc]; ring
                rw [e1, e2, e3]
                clear hMF hSF hMopt hSopt BR BR0 hLM hLS hFM hFS Mfact Sfact
                have hββ : c^2*p₁*α^2 = β^2 := by rw [hβdef, ← hss]; ring
                obtain ⟨xb, ⟨hxb0, hxbe⟩, hxb⟩ : ∃ xb ∈ Set.Icc 0 ε₁, xb + c*(1+α*xb)^2 = ε₁ := by
                  have := intermediate_value_Icc (f := fun x => x + c*(1+α*x)^2) hε₁.le (by fun_prop)
                  have hmem : ε₁ ∈ Set.Icc ((fun x => x + c*(1+α*x)^2) 0) ((fun x => x + c*(1+α*x)^2) ε₁) := by
                    show 0 + c*(1+α*0)^2 ≤ ε₁ ∧ ε₁ ≤ ε₁ + c*(1+α*ε₁)^2
                    constructor <;> linarith [mul_nonneg hc0 (sq_nonneg (1+α*ε₁))]
                  exact this hmem
                have cpos : 1/2 ≤ β^2 → 0 < c := by
                  intro hβ
                  rcases hc0.lt_or_eq with h | h
                  · exact h
                  · rw [hβdef, ← h] at hβ; norm_num at hβ
                have uniq : 1/2 ≤ β^2 → ∀ x, 0 ≤ x → (c*p₁ * min (xb + c*(1+α*xb)^2) ε₁ - 1/2*xb^2 ≤
                    c*p₁*min (x + c*(1+α*x)^2) ε₁ - 1/2*x^2) → x = xb := by
                  intro hβ x hx hle
                  have hcp := cpos hβ
                  rw [← hββ] at hβ
                  rw [hxb, min_self] at hle
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have hφ : x + c*(1+α*x)^2 < ε₁ := by
                      rw [← hxb]
                      have h2 : (0:ℝ) ≤ 2 + α*(xb+x) := by have := mul_nonneg hα (add_nonneg hxb0 hx); linarith
                      linarith [mul_nonneg (mul_nonneg (sub_pos.2 hlt).le (mul_nonneg hc0 hα)) h2]
                    rw [min_eq_left hφ.le, ← hxb] at hle
                    linarith [mul_nonneg (mul_nonneg (sub_pos.2 hlt).le (add_nonneg hxb0 hx)) (sub_nonneg.2 hβ),
                      mul_pos (sub_pos.2 hlt) (mul_pos hcp hp₁),
                      mul_nonneg (mul_nonneg (sub_pos.2 hlt).le (mul_pos hcp hp₁).le) (mul_nonneg hcp.le hα)]
                  · have hφ : ε₁ < x + c*(1+α*x)^2 := by
                      rw [← hxb]
                      have h2 : (0:ℝ) ≤ 2 + α*(xb+x) := by have := mul_nonneg hα (add_nonneg hxb0 hx); linarith
                      linarith [mul_nonneg (mul_nonneg (sub_pos.2 hgt).le (mul_nonneg hc0 hα)) h2]
                    rw [min_eq_right hφ.le] at hle
                    linarith [mul_pos (sub_pos.2 hgt) (by linarith : 0 < x + xb)]
                have core : 1/2 ≤ β^2 → xM = xb ∧ xS = xb := fun hβ =>
                  ⟨uniq hβ xM hMx (optM xb hxb0), uniq hβ xS hSx (optS xb hxb0)⟩
                have fin : 1/2 ≤ β^2 → sM xM 0 = c*(1+α*xb) ∧ sS xS 0 = c*(1+α*xb) ∧ xM = xb ∧ xS = xb := by
                  intro hβ
                  obtain ⟨hxM, hxS⟩ := core hβ
                  rw [hxM] at hyM; rw [hxS] at hyS
                  exact ⟨hxM ▸ hyM (le_of_eq hxb), hxS ▸ hyS (le_of_eq hxb), hxM, hxS⟩
                have hsck : p₁*(c*(1+α*xb))^2 = (s*c*(1+α*xb))^2 := by rw [← hss]; ring
                have hsq2 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
                have hsq2' := Real.sqrt_nonneg 2
                have hscb : s*c*(1+α*xb) = s*c + β*xb := by rw [hβdef]; ring
                refine ⟨?_, ?_, ?_⟩
                · intro h
                  have hβ1 : 1 ≤ β := by linarith
                  have hβ : 1/2 ≤ β^2 := by linarith [mul_le_mul hβ1 hβ1 zero_le_one (by linarith : (0:ℝ) ≤ β)]
                  have hcp := cpos hβ
                  obtain ⟨f1, f2, f3, f4⟩ := fin hβ
                  rw [f1, f2, f3, f4, hxb, min_self]
                  suffices hkey : xb^2 < p₁*(c*(1+α*xb))^2 by constructor <;> linarith
                  rw [hsck]
                  have : xb ≤ β * xb := le_mul_of_one_le_left hxb0 hβ1
                  have hlt : xb < s*c*(1+α*xb) := by
                    rw [hscb]; linarith [mul_pos hs0 hcp]
                  linarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < s*c*(1+α*xb) + xb)]
                · intro hq1 hq2 hT
                  have hβ : 1/2 ≤ β^2 := by
                    have := mul_self_le_mul_self hsq2' hq1
                    rw [hsq2] at this; linarith
                  have hD : 0 < 1 - β := by linarith
                  rw [lt_div_iff₀ (pow_pos (by linarith) 2)] at hT
                  obtain ⟨f1, f2, f3, f4⟩ := fin hβ
                  rw [f1, f2, f3, f4, hxb, min_self]
                  suffices hkey : xb^2 < p₁*(c*(1+α*xb))^2 by constructor <;> linarith
                  rw [hsck]
                  have hlt : xb < s*c*(1+α*xb) := by
                    by_contra hcon; push Not at hcon
                    have h1' : s*c ≤ xb*(1-β) := by rw [hβdef]; linarith
                    have h2' : s*c*(1-β) ≤ xb*(1-β)*(1-β) := mul_le_mul_of_nonneg_right h1' hD.le
                    have h3' : α*(s*c) ≤ α*(xb*(1-β)) := mul_le_mul_of_nonneg_left h1' hα
                    have hZ : 1 ≤ (1-β) + α*(xb*(1-β)) := by
                      have : α*(s*c) = β := by rw [hβdef]; ring
                      linarith
                    have hZ2 : 1 ≤ ((1-β) + α*(xb*(1-β)))^2 := by
                      linarith [mul_le_mul hZ hZ zero_le_one (by linarith : (0:ℝ) ≤ (1-β) + α*(xb*(1-β)))]
                    have h5 : ε₁*(1-β)^2 = xb*(1-β)^2 + c*((1-β) + α*(xb*(1-β)))^2 := by rw [← hxb]; ring
                    have hcZ := mul_le_mul_of_nonneg_left hZ2 hc0
                    linarith
                  have hn : 0 ≤ xb := hxb0
                  linarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < s*c*(1+α*xb) + xb)]
                · intro hq1 hq2 hT
                  have hβ : 1/2 ≤ β^2 := by
                    have := mul_self_le_mul_self hsq2' hq1
                    rw [hsq2] at this; linarith
                  have hD : 0 < 1 - β := by linarith
                  rw [div_le_iff₀ (pow_pos (by linarith) 2)] at hT
                  obtain ⟨f1, f2, f3, f4⟩ := fin hβ
                  rw [f1, f2, f3, f4, hxb, min_self]
                  suffices hkey : p₁*(c*(1+α*xb))^2 ≤ xb^2 by constructor <;> linarith
                  rw [hsck]
                  have hle : s*c*(1+α*xb) ≤ xb := by
                    by_contra hcon; push Not at hcon
                    have h1' : xb*(1-β) < s*c := by rw [hβdef]; linarith
                    have h2' : xb*(1-β)*(1-β) < s*c*(1-β) := mul_lt_mul_of_pos_right h1' hD
                    have h3' : α*(xb*(1-β)) ≤ α*(s*c) := mul_le_mul_of_nonneg_left h1'.le hα
                    have hZ0 : 0 ≤ (1-β) + α*(xb*(1-β)) := add_nonneg hD.le (mul_nonneg hα (mul_nonneg hxb0 hD.le))
                    have hZ : (1-β) + α*(xb*(1-β)) ≤ 1 := by
                      have : α*(s*c) = β := by rw [hβdef]; ring
                      linarith
                    have hZ2 : ((1-β) + α*(xb*(1-β)))^2 ≤ 1 := by
                      linarith [mul_le_mul hZ hZ hZ0 zero_le_one]
                    have h5 : ε₁*(1-β)^2 = xb*(1-β)^2 + c*((1-β) + α*(xb*(1-β)))^2 := by rw [← hxb]; ring
                    have hcZ := mul_le_mul_of_nonneg_left hZ2 hc0
                    linarith
                  have h0 : 0 ≤ s*c*(1+α*xb) := mul_nonneg (mul_nonneg hs0.le hc0) (by linarith [mul_nonneg hα hxb0])
                  linarith [mul_le_mul hle hle h0 hxb0]
              )
