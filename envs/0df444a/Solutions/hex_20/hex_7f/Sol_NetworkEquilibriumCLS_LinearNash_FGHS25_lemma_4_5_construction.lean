-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_4_5_construction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:39:55.733439+00:00
-- url     : https://prove2.me/submissions/4801bc83-c496-47db-90be-ea3df84a18bb

import Theorems.hex_c2.hex_ac.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_5_1_robust
import Theorems.hex_88.hex_f1.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_construction_data
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair

open Turing.MultiTapeTM

theorem lc_app_poly {f g : List Bool → List Bool} (hf : CookPvsNP.PolyTimeComputable f)
    (hg : CookPvsNP.PolyTimeComputable g) : CookPvsNP.PolyTimeComputable (fun s => f s ++ g s) := by
  have hh : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)
  obtain ⟨d, hd, hds⟩ := NadlerCLS.decoder_of_clib _ hh
  have := CookPvsNP.polyTimeComputable_comp _ _ (CookPvsNP.polyTimeComputable_tagged_pair f g hf hg) hd
  convert this using 1
  funext s
  simp only [Function.comp, hds]

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25 in
theorem solution : ∃ f : List Bool → List Bool, PolyTime f ∧
    ∀ C : FGHS22.KKTInstance, C.Valid →
      ∃ (gates : List TLGate) (ε' δ : ℚ) (N : ℕ) (Γ c d : ℝ)
        (a : Fin (N + 1) × Fin (N + 1) → ℝ) (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ),
        f (FGHS22.encKKT C) = encTL gates ε' δ ∧ TLValid gates ∧ 0 < ε' ∧ 0 < δ ∧
        0 < c ∧ (ε' : ℝ) = c * C.epsilon / 3 ∧ c * C.lipschitz ≤ 1 / 100 ∧
        (∀ x : Fin 2 → ℝ, InCube x → 0.49 ≤ c * FGHS22.kktF C x + d ∧ c * FGHS22.kktF C x + d ≤ 0.51) ∧
        (∀ x : Fin 2 → ℝ, InCube x → ∀ i, |c * FGHS22.kktGrad C x i| ≤ 0.001) ∧
        0 < N ∧ Odd N ∧ 1 / (N : ℝ) ≤ c * C.epsilon / 100 ∧ 12 / (1 / (N : ℝ)) ≤ Γ ∧
        (∀ q, 0.45 ≤ a q ∧ a q ≤ 0.55) ∧ (∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01) ∧
        (∀ q, |a q - (c * FGHS22.kktF C (gridPt N q) + d)| ≤ (1 / (N : ℝ)) ^ 2 / 100) ∧
        (∀ q i, |2 * g q i - c * FGHS22.kktGrad C (gridPt N q) i| ≤ 1 / (N : ℝ) / 100) ∧
        ∀ π : ℕ → ℝ, (∀ k, |π k| ≤ (δ : ℝ)) →
          ∃ A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ,
            (∀ q i, |A q i - a q| ≤ (1 / (N : ℝ)) ^ 2 / 100) ∧
            ∀ x : Fin 2 → ℝ, InCube x → tlOutput gates π x = mesaMax N Γ A g x := by
  obtain ⟨FG, Fd, hFG, hFd, H1⟩ := lemma_5_1_robust
  obtain ⟨P, E, hP, hE, H2⟩ := construction_data
  refine ⟨fun s => FG (P s) ++ (E s ++ Fd (P s)),
    lc_app_poly (CookPvsNP.polyTimeComputable_comp _ _ hP hFG)
      (lc_app_poly hE (CookPvsNP.polyTimeComputable_comp _ _ hP hFd)), ?_⟩
  intro C hC
  obtain ⟨n, m, Γ, δ', ε', c, d, B, rest, hPe, hEe, hn, hWF, hBn, hBm, hΓ, hδ', hc, hε', hcL,
    hrange, hgrad, hℓ, ha, hg, hapx, hgpx⟩ := H2 C hC
  have hΓ' : 12 * ((2 : ℚ) ^ n - 1) ≤ Γ := le_of_eq hΓ.symm
  have h2n : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hδ'p : 0 < δ' := by rw [hδ']; have : 0 < (2 : ℚ) ^ n - 1 := by linarith
                           positivity
  obtain ⟨gates, δ, hG, hD, hV, hδ, hrob⟩ := H1 n m Γ δ' B rest hn hWF hBn hBm hΓ' hδ'p ha hg
  have hNpos : 0 < 2 ^ n - 1 := by
    have : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    omega
  have hNcast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
  refine ⟨gates, ε', δ, 2 ^ n - 1, Γ, c, d, circA n m B, circG n m B, ?_, hV, ?_, hδ, ?_, hε', hcL,
    hrange, hgrad, hNpos, ?_, hℓ, ?_, ha, hg, hapx, hgpx, ?_⟩
  · show FG (P _) ++ (E _ ++ Fd (P _)) = _
    rw [hPe, hEe, hG, hD]; simp [encTL]
  · have : (0 : ℝ) < ε' := by
      rw [hε']; have := hC.1; have : (0 : ℝ) < C.epsilon := by exact_mod_cast this
      positivity
    exact_mod_cast this
  · exact_mod_cast hc
  · refine ⟨2 ^ (n - 1) - 1, ?_⟩
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  · rw [hNcast, hΓ]; push_cast
    have : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    field_simp; rfl
  · intro π hπ
    obtain ⟨A, hA, hout⟩ := hrob π hπ
    refine ⟨A, fun q i => ?_, hout⟩
    have := hA q i
    rw [hδ'] at this; push_cast at this; rw [hNcast]; simpa using this
