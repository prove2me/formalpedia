-- Prove2me | Definitions.hex_30.hex_55.Def_KCF_Sim_G
-- name    : KCF_Sim_G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:01:07.547798+00:00
-- url     : https://prove2.me/theorems/30552c51-7abd-4920-aecb-dab831ef58c5
-- title:
--   Randomized decision through preprocessing and interpretation
-- statement:
--   If an instance $a$ of an outer problem can be translated in polynomial time and space into an instance $f(a)$ of an inner problem with the same answer, the same number of vertices and the same running-time bound $T\ge 1$, then any randomized algorithm for the inner problem yields one for the outer problem with the same running time $O^*(T)$ and the same error bounds $\eta_Y,\eta_N$.
--
--   The proof runs the given program through the interpreter on the preprocessed input; coin strings of the outer run restrict to coin strings of the inner run, so the success probabilities coincide.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_5b.hex_46.Def_KCF_Sim_F

open Classical

/-! # Randomized decision through preprocessing and interpretation -/

namespace KColoringFaster.RAM
open CongruencyTU

theorem peval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem run_ansBits (P : Program) (c : ℕ → Bool) (I : List ℤ) :
    ∀ t, (run P noOracle c I t).ansBits = 0
  | 0 => rfl
  | t + 1 => by
    have ih := run_ansBits P c I t
    rw [run_succ]; unfold step
    split <;> simp_all [State.setNext, noOracle, bitSize]

theorem readBlock_single (r : ℕ → ℤ) (z : ℤ) :
    readBlock r 0 (r 0).toNat = [z] ↔ r 0 = 1 ∧ r 1 = z := by
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [readBlock, List.length_map, List.length_range, List.length_singleton] at hl
    have h0 : r 0 = 1 := by omega
    refine ⟨h0, ?_⟩
    rw [h0] at h
    simpa [readBlock] using h
  · rintro ⟨h0, h1⟩
    rw [h0]; simp [readBlock, h1]

theorem zOf_one (a b : ℤ) : zOf a b = 1 ↔ a = 1 ∧ b = 1 := by
  unfold zOf; split_ifs <;> simp_all

theorem zOf_zero (a b : ℤ) : zOf a b = 0 ↔ a = 1 ∧ b = 0 := by
  unfold zOf; split_ifs <;> simp_all

end KColoringFaster.RAM

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM

/-- Transfer of success probabilities: if every good outer coin string corresponds to a good inner
coin string obtained by truncation to `B ≤ B'` coins, the fractions agree. -/
theorem coinFrac_transfer (Q P : Program) (x y : List ℤ) (B B' : ℕ) (hB : B ≤ B')
    (GQ GP : List ℤ → Prop)
    (h : ∀ c' : Fin B' → Bool, GQ (outputAfter Q noOracle (extendCoins c') x B') ↔
      GP (outputAfter P noOracle (extendCoins (restrictCoins B (extendCoins c'))) y B)) :
    coinFrac Q x B' GQ = coinFrac P y B GP := by
  rw [coinFrac_eq_pr, coinFrac_eq_pr]
  have e1 : pr B' (fun c => GQ (outputAfter Q noOracle c x B')) =
      pr B' (fun c => GP (outputAfter P noOracle (extendCoins (restrictCoins B c)) y B)) := by
    unfold pr
    apply ex_congr
    intro c'
    simp only [h c']
  rw [e1]
  unfold pr
  rw [ex_depBelow B B' hB]
  · apply ex_congr; intro d; simp only [restrict_extendCoins]
  · intro c c' hcc
    have : restrictCoins B c = restrictCoins B c' := by
      funext i; exact hcc i i.isLt
    simp only [this]

/-- **Preprocess and interpret.** If a statement program `S` writes the inner encoding of `f a` at
`base a` (in polynomial time and space), then a randomized decision procedure for the inner problem
gives one for the outer problem with the same running-time bound `T ≥ 1` and the same errors. -/
theorem randDecides_of_build {α β : Type*} (enc : α → List ℤ) (nv : α → ℕ) (Dom Yes : α → Prop)
    (T : α → ℝ) (encI : β → List ℤ) (nvI : β → ℕ) (DomI YesI : β → Prop) (TI : β → ℝ)
    (ηY ηN : ℕ → ℝ) (f : α → β) (S : St) (base TB : α → ℕ) (r : Polynomial ℕ)
    (hf : ∀ a, Dom a → DomI (f a) ∧ (YesI (f a) ↔ Yes a) ∧ nvI (f a) = nv a ∧ TI (f a) = T a)
    (hT : ∀ a, Dom a → 1 ≤ T a)
    (hx : ∀ a, Dom a → 1 ≤ (enc a).length)
    (hσ : ∀ a, Dom a → bitSize (encI (f a)) ≤ r.eval (bitSize (enc a)))
    (hbase : ∀ a, Dom a → 26 ≤ base a ∧ base a ≤ r.eval (bitSize (enc a)))
    (hTB : ∀ a, Dom a → TB a ≤ r.eval (bitSize (enc a)))
    (hS : ∀ a W, Dom a → r.eval (bitSize (enc a)) < W →
      SHT W S (PreS (enc a)) (BuildPost (encI (f a)) (base a)) (TB a))
    (h : RandDecides encI nvI DomI YesI TI ηY ηN) :
    RandDecides enc nv Dom Yes T ηY ηN := by
  obtain ⟨P, p, q, hP⟩ := h
  obtain ⟨CP, hCP⟩ : ∃ n : ℕ, n = P.length + (P.map insMax).sum + 110 := ⟨_, rfl⟩
  obtain ⟨KP, hKP⟩ : ∃ n : ℕ, n = 3 * P.length + 40 := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : Polynomial ℕ, q' = (Polynomial.X + 8) * Polynomial.C (2 ^ 55) + 1 +
    q.comp r + r + Polynomial.C CP := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Polynomial ℕ, p' = Polynomial.C (300 + 2 * KP) + 7 * Polynomial.X + r +
    Polynomial.C KP * p.comp r := ⟨_, rfl⟩
  refine ⟨(simCode S P).compile 0, p', q', fun a ha => ?_⟩
  obtain ⟨hD, hYes, hnv, hTI⟩ := hf a ha
  obtain ⟨hR, hGY, hGN⟩ := hP (f a) hD
  rw [hTI] at hR hGY hGN
  obtain ⟨σx, hσx⟩ : ∃ n, n = bitSize (enc a) := ⟨_, rfl⟩
  obtain ⟨σy, hσy⟩ : ∃ n, n = bitSize (encI (f a)) := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ n, n = r.eval σx := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n, n = q.eval R := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ n, n = q'.eval σx := ⟨_, rfl⟩
  have hWe : W = (σx + 8) * 2 ^ 55 + 1 + A + R + CP := by
    rw [hWd, hA, hRe, hq']; simp only [ Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_ofNat]
  obtain ⟨PR, hPR⟩ : ∃ n, n = p.eval R := ⟨_, rfl⟩
  have hp'e : p'.eval σx = 300 + 2 * KP + 7 * σx + R + KP * PR := by
    rw [hPR, hRe, hp']; simp only [ Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat]
  obtain ⟨hb26, hbR⟩ := hbase a ha
  rw [← hσx, ← hRe] at hbR
  have hσyR : σy ≤ R := by rw [hσy, hRe, hσx]; exact hσ a ha
  have hqy : q.eval σy ≤ A := by rw [hA]; exact peval_mono q hσyR
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = 2 ^ (q.eval σy) := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ n : ℕ, n = E + R + CP := ⟨_, rfl⟩
  have hiM : ∀ ins ∈ P, insMax ins ≤ M := by
    intro ins hins
    have : insMax ins ≤ (P.map insMax).sum := List.le_sum_of_mem (List.mem_map_of_mem hins)
    omega
  have hWM : 4 * M + 4 < 2 ^ W := by
    have e1 : E ≤ 2 ^ (A + R + CP) := hE ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : R ≤ 2 ^ (A + R + CP) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e3 : CP ≤ 2 ^ (A + R + CP) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e4 : 2 ^ (A + R + CP + 4) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at e4
    have : 1 ≤ 2 ^ (A + R + CP) := Nat.one_le_two_pow
    omega
  have hMpro : growL proPre (2 ^ (bitSize (enc a) + 8)) < 2 ^ W := by
    have h := growL_le_pow proPre (2 ^ (bitSize (enc a) + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) ?_)
    rw [← hσx]; omega
  have hS' := hS a W ha (by rw [← hσx, ← hRe]; omega)
  have hT1 := hT a ha
  obtain ⟨B, hB⟩ : ∃ n, n = budget p (encI (f a)) (T a) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ n, n = budget p' (enc a) (T a) := ⟨_, rfl⟩
  have hBB : B ≤ B' := by
    rw [hB, hB']
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have h1 : p.eval σy ≤ p.eval R := peval_mono p hσyR
    have h2 : p.eval σy ≤ p'.eval σx := by rw [hp'e, ← hPR] at *; nlinarith
    rw [← hσx, ← hσy]
    exact_mod_cast h2
  -- one run
  have run_fact : ∀ c' : Fin B' → Bool,
      RunBounded ((simCode S P).compile 0) noOracle (extendCoins c') (enc a) B' q' 0 ∧
      outputAfter ((simCode S P).compile 0) noOracle (extendCoins c') (enc a) B' =
        [zOf ((run P noOracle (extendCoins (restrictCoins B (extendCoins c'))) (encI (f a)) B).reg 0)
          ((run P noOracle (extendCoins (restrictCoins B (extendCoins c'))) (encI (f a)) B).reg 1)] := by
    intro c'
    obtain ⟨c, hc⟩ : ∃ c, c = extendCoins c' := ⟨_, rfl⟩
    rw [← hc]
    obtain ⟨d, hd⟩ : ∃ d, d = extendCoins (restrictCoins B c) := ⟨_, rfl⟩
    rw [← hd]
    have hRd : RunBounded P noOracle d (encI (f a)) B q 0 := by rw [hd, hB]; exact hR _
    have key := run_eq_of_bounded P noOracle d c (encI (f a)) B q 0 hRd
      (fun i hi => by rw [hd]; exact extendCoins_restrict B c i hi)
    have hcs : cs c 0 = c := by funext i; simp [cs]
    have hit : ∀ u, (step P noOracle (cs c 0))^[u] (initState (encI (f a))) =
        run P noOracle d (encI (f a)) u := by
      intro u; rw [hcs, ← run_eq_iterate, key]
    have hh : isHalted P ((step P noOracle (cs c 0))^[B] (initState (encI (f a)))) = true := by
      rw [hit]
      obtain ⟨⟨t0, h0, k0⟩, _⟩ := hRd
      rw [run_at_budget P noOracle d _ t0 B h0 k0]; exact h0
    have hbd : ∀ u ≤ B, ∀ j,
        (((step P noOracle (cs c 0))^[u] (initState (encI (f a)))).reg j).natAbs ≤ M := by
      intro u _ j
      rw [hit]
      have h1 := hRd.2 u j
      rw [run_ansBits, ← hσy] at h1
      simp only [Nat.add_zero] at h1
      have h2 := (Nat.lt_size_self ((run P noOracle d (encI (f a)) u).reg j).natAbs).trans_le
        (Nat.pow_le_pow_right (by norm_num) h1)
      rw [← hE] at h2
      omega
    obtain ⟨m', e, hpost, hcost⟩ := simCode_run S P (enc a) (encI (f a)) W (TB a) M (base a) c B
      (hx a ha) hMpro hS' hiM (by omega) hb26 (by omega) (by omega) hWM hh hbd
    rw [hit] at hpost
    have hTBa := hTB a ha
    rw [← hσx, ← hRe] at hTBa
    have hcostB : m'.cost ≤ B' := by
      have hpro : proCost (enc a).length ≤ 60 + 7 * σx := by
        have := length_le_bitSize (enc a); rw [← hσx] at this; unfold proCost; omega
      have hem : emCost 1 = 23 := rfl
      have hn : m'.cost ≤ 300 + 7 * σx + R + KP * (B + 1) := by
        rw [hKP]; omega
      have hBr : (B : ℝ) ≤ (PR : ℝ) * T a + 1 := by
        have h1 : p.eval σy ≤ PR := hPR ▸ peval_mono p hσyR
        have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((p.eval σy : ℕ) : ℝ) * T a by positivity)
        have h3 : ((p.eval σy : ℕ) : ℝ) * T a ≤ (PR : ℝ) * T a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by linarith)
        have : (B : ℝ) = (⌈((p.eval σy : ℕ) : ℝ) * T a⌉₊ : ℝ) := by rw [hB, hσy]; rfl
        linarith
      have hreal : (m'.cost : ℝ) ≤ ((300 + 2 * KP + 7 * σx + R + KP * PR : ℕ) : ℝ) * T a := by
        have hn' : (m'.cost : ℝ) ≤ 300 + 7 * σx + R + KP * ((B : ℝ) + 1) := by exact_mod_cast hn
        have hKP0 : (0 : ℝ) ≤ KP := by positivity
        calc (m'.cost : ℝ) ≤ 300 + 7 * σx + R + KP * ((B : ℝ) + 1) := hn'
          _ ≤ 300 + 7 * σx + R + KP * (((PR : ℝ) * T a + 1) + 1) := by gcongr
          _ = (300 + 7 * σx + R + 2 * KP) * 1 + KP * PR * T a := by ring
          _ ≤ (300 + 7 * σx + R + 2 * KP) * T a + KP * PR * T a := by gcongr
          _ = ((300 + 2 * KP + 7 * σx + R + KP * PR : ℕ) : ℝ) * T a := by push_cast; ring
      have hB'ge : ((300 + 2 * KP + 7 * σx + R + KP * PR : ℕ) : ℝ) * T a ≤ B' := by
        rw [hB', ← hp'e, hσx]; exact Nat.le_ceil _
      exact_mod_cast hreal.trans hB'ge
    have hIW : bitSize (enc a) ≤ W := by omega
    obtain ⟨hrun, hout⟩ := exec_top e noOracle B' q' 0 hIW (by rw [hWd, hσx, Nat.add_zero]) hcostB
    refine ⟨hrun, ?_⟩
    rw [hout]
    simp only [outputOf, MS.toSt]
    exact readBlock_of_emPost _ _ hpost
  have hall : AllRunsBounded ((simCode S P).compile 0) q' (enc a) B' := fun c' => (run_fact c').1
  rw [hB'] at hall run_fact hBB
  refine ⟨hall, fun hy => ?_, fun hn => ?_⟩
  · rw [coinFrac_transfer _ P (enc a) (encI (f a)) B _ hBB (· = [1]) (· = [1]) (fun c' => by
      rw [(run_fact c').2]
      simp only [outputAfter, outputOf, List.cons.injEq, and_true, readBlock_single, zOf_one])]
    rw [← hnv, hB]; exact hGY (hYes.mpr hy)
  · rw [coinFrac_transfer _ P (enc a) (encI (f a)) B _ hBB (· = [0]) (· = [0]) (fun c' => by
      rw [(run_fact c').2]
      simp only [outputAfter, outputOf, List.cons.injEq, and_true, readBlock_single, zOf_zero])]
    rw [← hnv, hB]; exact hGN (fun h => hn (hYes.mp h))

end KColoringFaster.ListBootstrap


