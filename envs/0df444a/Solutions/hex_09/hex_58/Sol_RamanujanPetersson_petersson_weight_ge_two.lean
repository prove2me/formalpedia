-- Prove2me | solution 1 for RamanujanPetersson.petersson_weight_ge_two
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-01T00:53:05.351742+00:00
-- url     : https://prove2.me/submissions/63013877-c68e-4e4c-99ff-0d72f747e179
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_92.hex_ba.Thm_RamanujanPetersson_exists_gamma1_cuspForm_qExpansion_eq
import Theorems.hex_fc.hex_6b.Thm_RamanujanPetersson_gamma1_coeff_eq_sum_eigenform_shifts
import Theorems.hex_97.hex_67.Thm_RamanujanPetersson_deligne_hecke_root_bound
import Theorems.hex_10.hex_13.Thm_RamanujanPetersson_eigen_shift_sum_isBigO

open UpperHalfPlane Filter Asymptotics MatrixGroups ModularForm

set_option autoImplicit false

theorem solution (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (k : ℤ) (hk2 : 2 ≤ k)
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (qExpansion (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty f).coeff n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) := by
  have hk : 1 ≤ k := by omega
  -- root bound at good primes for every normalized eigenform of weight k ≥ 2 (child deligne_hecke_root_bound)
  have hroot_gen : ∀ (L : ℕ), 0 < L → ∀ (χ : DirichletCharacter ℂ L)
      (F : CuspForm ((CongruenceSubgroup.Gamma1 L : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) k),
      (∀ γ ∈ CongruenceSubgroup.Gamma0 L, (⇑F ∣[k] γ) = χ ((γ 1 1 : ℤ) : ZMod L) • ⇑F) →
      (qExpansion 1 F).coeff 1 = 1 →
      (∀ p n : ℕ, p.Prime →
        (qExpansion 1 F).coeff (p * n) =
          (qExpansion 1 F).coeff p * (qExpansion 1 F).coeff n -
            (if p ∣ L then 0 else
              χ (p : ZMod L) * (p : ℂ) ^ (k - 1) *
                (if p ∣ n then (qExpansion 1 F).coeff (n / p) else 0))) →
      ∀ p : ℕ, p.Prime → ¬ p ∣ L → ∀ α : ℂ,
        α ^ 2 - (qExpansion 1 F).coeff p * α + χ (p : ZMod L) * (p : ℂ) ^ (k - 1) = 0 →
          ‖α‖ ≤ (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    intro L hL χ F hχ h1 hrec p hp hpL α hα
    have hgood : ∀ q n : ℕ, q.Prime → ¬ q ∣ L →
        (qExpansion 1 F).coeff (q * n) =
          (qExpansion 1 F).coeff q * (qExpansion 1 F).coeff n -
            χ (q : ZMod L) * (q : ℂ) ^ (k - 1) *
              (if q ∣ n then (qExpansion 1 F).coeff (n / q) else 0) := by
      intro q n hq hqL
      have h := hrec q n hq
      rw [if_neg hqL] at h
      exact h
    exact RamanujanPetersson.deligne_hecke_root_bound L hL k hk2 χ F hχ h1 hgood p hp hpL α hα
  obtain ⟨M, hM, g, hfg⟩ := RamanujanPetersson.exists_gamma1_cuspForm_qExpansion_eq Γ hΓ k f
  obtain ⟨r, c, d, L, χ, F, hdL, hχ, h1, hrec, hbad, hsum⟩ :=
    RamanujanPetersson.gamma1_coeff_eq_sum_eigenform_shifts M hM k hk g
  have hfun : (fun n : ℕ => (qExpansion (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty f).coeff n)
      = fun n : ℕ => ∑ i, c i * (if d i ∣ n then (qExpansion 1 (F i)).coeff (n / d i) else 0) := by
    funext n
    rw [hfg n, hsum n]
  rw [hfun]
  exact RamanujanPetersson.eigen_shift_sum_isBigO k hk ε hε r c d L χ (fun i n => (qExpansion 1 (F i)).coeff n)
    (fun i => (hdL i).1) h1 hrec hbad
    (fun i p hp hpL α hα => hroot_gen (L i) (hdL i).2.1 (χ i) (F i) (hχ i) (h1 i) (hrec i)
      p hp hpL α hα)
