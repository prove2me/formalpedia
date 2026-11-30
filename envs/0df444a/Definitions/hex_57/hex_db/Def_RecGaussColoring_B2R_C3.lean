-- Prove2me | Definitions.hex_57.hex_db.Def_RecGaussColoring_B2R_C3
-- name    : RecGaussColoring_B2R_C3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T21:50:35.147128+00:00
-- url     : https://prove2.me/theorems/57dbbf4b-f478-5003-a02c-87c0655f8f1c
-- title:
--   B2R RAM combination, part 3: one colouring step and main loop
-- statement:
--   Part 3 of the verified integer-RAM implementation of the randomized progress-to-colouring combination (Narang–Tang, Appendix B, Theorem B.2, randomized half).
--
--   It assembles one step **FINDIS** (a single vertex for tiny $V$; otherwise GAME, then either the accumulated set $U$ when $|V|\le 4R_2$, or SPARSE) and proves that with probability at least $1-2^{-(n+2)}$ it returns either a nonempty independent $S\subseteq V$ with $|V|\le K_c\, f(n)\,|S|$, or a pair $u\ne v$ that receives the same colour in every proper 3-colouring. It also contains the first half of the main colouring loop (set-up, colouring and merging of vertices, and the loop invariant).
-- source:
--   Narang–Tang, STOC'27 #295, Appendix B, Theorem B.2 (p. 26); Blum 1994 Lemma 1; Karger–Thorup 2012 §8

import Definitions.hex_d3.hex_fa.Def_RecGaussColoring_B2R_C2

set_option maxHeartbeats 1000000

open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
def memF {n : ℕ} (S : Finset (Fin n)) (j : ℕ) : Prop := ∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ S
def indZ (p : Prop) : ℤ := if p then 1 else 0
theorem isSet_iff (σ : ℕ → ℤ) (b n : ℕ) (S : Finset (Fin n)) :
    IsSet σ b n S ↔ ∀ j < n, σ (b + j) = indZ (memF S j) := by
  constructor
  · intro h j hj
    rw [h ⟨j, hj⟩]
    unfold indZ memF
    by_cases hm : (⟨j, hj⟩ : Fin n) ∈ S
    · rw [if_pos hm, if_pos ⟨hj, hm⟩]
    · rw [if_neg hm, if_neg]
      rintro ⟨h', hm'⟩; exact hm hm'
  · intro h i
    rw [h i.val i.isLt]
    unfold indZ memF
    by_cases hm : i ∈ S
    · rw [if_pos hm, if_pos ⟨i.isLt, hm⟩]
    · rw [if_neg hm, if_neg]
      rintro ⟨h', hm'⟩; exact hm hm'
theorem card_filter_memF {n : ℕ} (V : Finset (Fin n)) :
    ((Finset.range n).filter (memF V)).card = V.card := by
  have : (Finset.range n).filter (memF V) = V.map Fin.valEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply, memF]
    constructor
    · rintro ⟨hj, h, hm⟩; exact ⟨⟨j, h⟩, hm, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.isLt, a.isLt, ha⟩
  rw [this, Finset.card_map]
theorem card_filter_range_succ (p : ℕ → Prop) (j : ℕ) :
    ((Finset.range (j + 1)).filter p).card =
      ((Finset.range j).filter p).card + (if p j then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hp : p j
  · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hp, if_neg hp]; simp
theorem card_filter_range_le (p : ℕ → Prop) (j : ℕ) : ((Finset.range j).filter p).card ≤ j := by
  calc _ ≤ (Finset.range j).card := Finset.card_filter_le _ _
    _ = j := Finset.card_range j
theorem rg_eq (P : Prm) (n k : ℕ) : rg P n k = rg P n 0 + k * SZ P n := by
  unfold rg; ring
theorem rg0_ge (P : Prm) (n : ℕ) : 81 + 17 * (n * n) ≤ rg P n 0 := by
  unfold rg inBase; omega
theorem n_le_SZ (P : Prm) (n : ℕ) : n + 4 ≤ SZ P n := by
  unfold SZ
  have : n ≤ n * n + n := Nat.le_add_left _ _
  nlinarith [Nat.zero_le (tP P)]
theorem rg_mono (P : Prm) (n : ℕ) {k l : ℕ} (h : k ≤ l) : rg P n k ≤ rg P n l := by
  rw [rg_eq P n k, rg_eq P n l]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem rg_add_lt (P : Prm) (n : ℕ) {k j : ℕ} (hj : j < n) : rg P n k + j < rg P n (k + 1) := by
  rw [rg_eq P n k, rg_eq P n (k + 1)]
  have := n_le_SZ P n
  rw [Nat.add_mul, one_mul]; omega
theorem rg_succ (P : Prm) (n k : ℕ) : rg P n (k + 1) = rg P n k + SZ P n := by
  rw [rg_eq P n k, rg_eq P n (k + 1)]; ring
theorem rg21_le (P : Prm) (n STEP : ℕ) : rg P n 21 ≤ NBmax P n STEP := by
  unfold NBmax; omega
theorem lt_of_WOK {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) {x : ℕ}
    (hx : x ≤ NBmax P n STEP) : x < 2 ^ W := by
  unfold WOK at h
  have h1 : 1 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := Nat.one_le_pow _ _ (by positivity)
  have h2 : 1 ≤ 2 ^ 64 := Nat.one_le_two_pow
  calc x < NBmax P n STEP + 1 := by omega
    _ ≤ 2 ^ 64 * (NBmax P n STEP + 1) * (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := by
        calc NBmax P n STEP + 1 = 1 * (NBmax P n STEP + 1) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) h1
    _ < 2 ^ W := h
theorem natAbs_lt_of_WOK {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) {x : ℕ}
    (hx : x ≤ NBmax P n STEP) : ((x : ℤ)).natAbs < 2 ^ W := by
  rw [Int.natAbs_natCast]; exact lt_of_WOK h hx
def adr (k i : ℕ) : Ex := .add (.add (.v 30) (.mul (.v 29) (.c k))) (.v i)
theorem adr_depth (k i : ℕ) : (adr k i).depth = 3 := by simp [adr, Ex.depth]
theorem adr_size (k i : ℕ) : (adr k i).size = 7 := by simp [adr, Ex.size]
theorem adr_spec {P : Prm} {n STEP W : ℕ} (hw : WOK P n STEP W) (σ : ℕ → ℤ)
    (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (k i j : ℕ) (hk : k ≤ 20) (hi : 16 ≤ i)
    (hσi : σ i = j) (hj : j < n) :
    (adr k i).ok W σ ∧ (adr k i).eval σ = ((rg P n k + j : ℕ) : ℤ) := by
  have hkS : k * SZ P n ≤ NBmax P n STEP := by
    have := rg_mono P n (show k ≤ 21 by omega)
    have := rg21_le P n STEP
    rw [rg_eq P n k] at *; omega
  have hrk : rg P n k + j ≤ NBmax P n STEP := by
    have := rg_add_lt P n (k := k) hj
    have := rg_mono P n (show k + 1 ≤ 21 by omega)
    have := rg21_le P n STEP
    omega
  have hr0 : rg P n k = rg P n 0 + k * SZ P n := rg_eq P n k
  have hk' : k ≤ NBmax P n STEP := by
    have := n_le_SZ P n
    calc k ≤ k * SZ P n := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := hkS
  refine ⟨⟨⟨by simp [Ex.ok], ⟨by simp [Ex.ok], natAbs_lt_of_WOK hw hk', ?_⟩, ?_⟩, hi, ?_⟩, ?_⟩
  · simp only [Ex.eval, h29]
    rw [show (SZ P n : ℤ) * (k : ℤ) = ((k * SZ P n : ℕ) : ℤ) by push_cast; ring]
    exact natAbs_lt_of_WOK hw hkS
  · simp only [Ex.eval, h29, h30]
    rw [show (rg P n 0 : ℤ) + (SZ P n : ℤ) * (k : ℤ) = ((rg P n k : ℕ) : ℤ) by rw [hr0]; push_cast; ring]
    exact natAbs_lt_of_WOK hw (by omega)
  · simp only [Ex.eval, h29, h30, hσi]
    rw [show (rg P n 0 : ℤ) + (SZ P n : ℤ) * (k : ℤ) + (j : ℤ) = ((rg P n k + j : ℕ) : ℤ) by
      rw [hr0]; push_cast; ring]
    exact natAbs_lt_of_WOK hw hrk
  · simp only [adr, Ex.eval, h29, h30, hσi]; rw [hr0]; push_cast; ring
theorem softPower_ge_one (P : Prm) (hP : Ok P) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ softPower P.α P.k n := by
  unfold softPower
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ P.α := Real.one_le_rpow (by exact_mod_cast hn) hP.hα0.le
  have h3 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ P.k := one_le_pow₀ h3
  nlinarith
theorem M0_le_Kc (P : Prm) : (M0 P : ℝ) ≤ Kc P := by
  unfold Kc; exact le_max_of_le_right (le_max_right _ _)
theorem U_le_Kc (P : Prm) : 4 * (1 + P.C) ≤ Kc P := by
  unfold Kc; exact le_max_of_le_left (le_max_right _ _)
theorem big_single (P : Prm) (hP : Ok P) {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ M0 P) :
    (m : ℝ) ≤ Kc P * softPower P.α P.k n * (1 : ℕ) := by
  have h1 := softPower_ge_one P hP hn
  have h2 := M0_le_Kc P
  have h3 : (m : ℝ) ≤ M0 P := by exact_mod_cast hm
  have h4 : (0 : ℝ) ≤ M0 P := by positivity
  push_cast
  nlinarith
theorem big_useU (P : Prm) (hP : Ok P) {n : ℕ} (hn : 1 ≤ n) {m R2 u : ℕ}
    (hR : (R2 : ℝ) ≤ (1 + P.C * softPower P.α P.k n) * u) (hm : m ≤ 4 * R2) :
    (m : ℝ) ≤ Kc P * softPower P.α P.k n * u := by
  have h1 := softPower_ge_one P hP hn
  have h2 := U_le_Kc P
  have hC := hP.hC
  have hm' : (m : ℝ) ≤ 4 * R2 := by exact_mod_cast hm
  have hu : (0 : ℝ) ≤ u := by positivity
  have h5 : (1 + P.C * softPower P.α P.k n) ≤ (1 + P.C) * softPower P.α P.k n := by nlinarith
  have h6 : (4 * (1 + P.C)) * softPower P.α P.k n ≤ Kc P * softPower P.α P.k n :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  calc (m : ℝ) ≤ 4 * R2 := hm'
    _ ≤ 4 * ((1 + P.C * softPower P.α P.k n) * u) := by linarith
    _ ≤ 4 * ((1 + P.C) * softPower P.α P.k n * u) := by nlinarith
    _ = (4 * (1 + P.C)) * softPower P.α P.k n * u := by ring
    _ ≤ Kc P * softPower P.α P.k n * u := mul_le_mul_of_nonneg_right h6 hu
theorem M0_ge_two (P : Prm) : 2 ≤ M0 P := by unfold M0; omega
def CSTEP (dM : ℕ) : St :=
  .seq (.asg 46 (.mod (.v 45) (.c 2))) (.seq (.asg 45 (.div (.v 45) (.c 2)))
    (.ite (.add (.v 46) (.c 1)) (.c dM) (.asg 47 (.c 1))
      (.ite (.c ((dM : ℤ) + 1)) (.v 46) (.asg 47 (.c 0)) .skip)))
def CSTEPS (M : ℕ) : ℕ → St
  | 0 => .skip
  | j + 1 => .seq (CSTEPS M j) (CSTEP (M / 2 ^ j % 2))
theorem lex_digit (y M j : ℕ) :
    (y % 2 ^ (j + 1) ≤ M % 2 ^ (j + 1)) ↔
      (y / 2 ^ j % 2 < M / 2 ^ j % 2 ∨
        (y / 2 ^ j % 2 = M / 2 ^ j % 2 ∧ y % 2 ^ j ≤ M % 2 ^ j)) := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
  have h1 : y % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have h2 : M % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have ha : y / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hc : M / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize y / 2 ^ j % 2 = a at *
  generalize M / 2 ^ j % 2 = c at *
  generalize y % 2 ^ j = r at *
  generalize M % 2 ^ j = s at *
  generalize 2 ^ j = Q at *
  interval_cases a <;> interval_cases c <;> simp <;> omega
theorem cstep_ht {W : ℕ} (hW : 3 < 2 ^ W) (M y0 j : ℕ) (hy : y0 < 2 ^ W) (σ0 : ℕ → ℤ)
    (h45 : σ0 45 = ((y0 / 2 ^ j : ℕ) : ℤ))
    (h47 : σ0 47 = indZ (y0 % 2 ^ j ≤ M % 2 ^ j)) :
    SHT W (CSTEP (M / 2 ^ j % 2)) (· = σ0)
      (fun σ => (∀ a, a ≠ 45 → a ≠ 46 → a ≠ 47 → σ a = σ0 a) ∧
        σ 45 = ((y0 / 2 ^ (j + 1) : ℕ) : ℤ) ∧ σ 47 = indZ (y0 % 2 ^ (j + 1) ≤ M % 2 ^ (j + 1)))
      (CSTEP (M / 2 ^ j % 2)).cost := by
  apply SHT.of_wp (by simp [CSTEP, St.dok, Ex.depth]) _ le_rfl
  rintro σ rfl
  have hyj : y0 / 2 ^ j ≤ y0 := Nat.div_le_self _ _
  have hd2 : M / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hdiv : y0 / 2 ^ j / 2 = y0 / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hmod : ((y0 / 2 ^ j : ℕ) : ℤ) % 2 = ((y0 / 2 ^ j % 2 : ℕ) : ℤ) := by push_cast; rfl
  have hdv : ((y0 / 2 ^ j : ℕ) : ℤ) / 2 = ((y0 / 2 ^ j / 2 : ℕ) : ℤ) := by push_cast; rfl
  have hyd : y0 / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  simp only [CSTEP, wp, Ex.ok, Ex.eval, Function.update_self,
    Function.update_of_ne (show (45:ℕ) ≠ 46 by norm_num),
    Function.update_of_ne (show (46:ℕ) ≠ 45 by norm_num), h45, hmod, hdv]
  have nok : ∀ x : ℕ, x < 2 ^ W → ((x : ℤ)).natAbs < 2 ^ W := fun x hx => by
    rw [Int.natAbs_natCast]; exact hx
  have nok1 : ∀ x : ℕ, x + 1 < 2 ^ W → ((x : ℤ) + 1).natAbs < 2 ^ W := fun x hx => by
    rw [show ((x : ℤ) + 1) = ((x + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; exact hx
  have c1 : Int.natAbs 1 < 2 ^ W := by rw [show Int.natAbs 1 = 1 from rfl]; omega
  have c0 : Int.natAbs 0 < 2 ^ W := by rw [show Int.natAbs 0 = 0 from rfl]; omega
  have c2 : Int.natAbs 2 < 2 ^ W := by rw [show Int.natAbs 2 = 2 from rfl]; omega
  have hfr : ∀ (z1 z2 z3 : ℤ) (a : ℕ), a ≠ 45 → a ≠ 46 → a ≠ 47 →
      Function.update (Function.update (Function.update σ 46 z1) 45 z2) 47 z3 a = σ a := by
    intro z1 z2 z3 a h1 h2 h3
    rw [Function.update_of_ne h3, Function.update_of_ne h1, Function.update_of_ne h2]
  have hfr' : ∀ (z1 z2 : ℤ) (a : ℕ), a ≠ 45 → a ≠ 46 → a ≠ 47 →
      Function.update (Function.update σ 46 z1) 45 z2 a = σ a := by
    intro z1 z2 a h1 h2 h3
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  refine ⟨by norm_num, ⟨by norm_num, c2, nok _ (by omega)⟩, by norm_num,
    ⟨by norm_num, c2, nok _ (by omega)⟩, ⟨by norm_num, c1, nok1 _ (by omega)⟩, nok _ (by omega),
    ?_, ?_⟩
  · intro hle
    refine ⟨by norm_num, c1, hfr _ _ _, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), Function.update_self, hdiv]
    · unfold indZ
      rw [if_pos ((lex_digit y0 M j).2 (Or.inl (by norm_cast at hle)))]
  · intro hlt
    refine ⟨nok1 _ (by omega), by norm_num, ?_, ?_⟩
    · intro hle
      refine ⟨by norm_num, c0, hfr _ _ _, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num), Function.update_self, hdiv]
      · unfold indZ
        rw [if_neg]
        intro hh
        rcases (lex_digit y0 M j).1 hh with h | h
        · (norm_cast at hlt hle) <;> omega
        · (norm_cast at hlt hle) <;> omega
    · intro hgt
      refine ⟨hfr' _ _, by rw [hdiv], ?_⟩
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), h47]
      unfold indZ
      have hd : y0 / 2 ^ j % 2 = M / 2 ^ j % 2 := by norm_cast at hlt hgt; omega
      congr 1
      apply propext
      rw [lex_digit y0 M j]
      constructor
      · intro h; exact Or.inr ⟨hd, h⟩
      · rintro (h | h)
        · omega
        · exact h.2
theorem SHT.of_forall3 {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T :=
  fun σ hσ => h σ hσ σ rfl
theorem csteps_ht {W : ℕ} (hW : 3 < 2 ^ W) (M y0 : ℕ) (hy : y0 < 2 ^ W) :
    ∀ (j : ℕ) (σ0 : ℕ → ℤ), σ0 45 = (y0 : ℤ) → σ0 47 = 1 →
    SHT W (CSTEPS M j) (· = σ0)
      (fun σ => (∀ a, a ≠ 45 → a ≠ 46 → a ≠ 47 → σ a = σ0 a) ∧
        σ 45 = ((y0 / 2 ^ j : ℕ) : ℤ) ∧ σ 47 = indZ (y0 % 2 ^ j ≤ M % 2 ^ j))
      (CSTEPS M j).cost
  | 0, σ0, h45, h47 => by
    refine (SHT.skip _).mono (fun σ h => h) ?_ le_rfl
    rintro σ rfl
    refine ⟨fun a _ _ _ => rfl, by simp [h45], ?_⟩
    rw [h47]; unfold indZ; rw [if_pos (by simp [Nat.mod_one])]
  | j + 1, σ0, h45, h47 => by
    refine SHT.seq (csteps_ht hW M y0 hy j σ0 h45 h47) ?_
    apply SHT.of_forall3
    rintro σ1 ⟨hfr, h45', h47'⟩
    refine (cstep_ht hW M y0 j hy σ1 h45' h47').mono (fun σ h => h) ?_ le_rfl
    rintro σ ⟨hfr2, h1, h2⟩
    exact ⟨fun a h1 h2 h3 => (hfr2 a h1 h2 h3).trans (hfr a h1 h2 h3), h1, h2⟩
theorem sht_asg_eq {W : ℕ} {i : ℕ} {e : Ex} {σ : ℕ → ℤ} {z : ℤ} (h16 : 16 ≤ i)
    (hd : e.depth ≤ 16) (hok : e.ok W σ) (hv : e.eval σ = z) :
    SHT W (.asg i e) (· = σ) (· = Function.update σ i z) (e.size + 1) :=
  SHT.asg hd (fun σ' h => by subst h; exact ⟨h16, hok, by rw [hv]⟩)
theorem sht_wr_eq {W : ℕ} {a v : Ex} {σ : ℕ → ℤ} {b : ℕ} {z : ℤ} (hda : a.depth ≤ 16)
    (hdv : v.depth ≤ 15) (hoka : a.ok W σ) (hokv : v.ok W σ) (ha : a.eval σ = (b : ℤ))
    (hb : 16 ≤ b) (hv : v.eval σ = z) :
    SHT W (.wr a v) (· = σ) (· = Function.update σ b z) (a.size + v.size + 1) :=
  SHT.wr hda hdv (fun σ' h => by
    subst h
    refine ⟨hoka, hokv, by rw [ha]; exact_mod_cast hb, ?_⟩
    rw [ha, hv, Int.toNat_natCast])
def CMP (P : Prm) : St :=
  .seq (.asg 45 (.v 40)) (.seq (.asg 47 (.c 1)) (.seq (CSTEPS (M0 P - 1) (M0 P))
    (.seq (.ite (.c 1) (.v 45) (.asg 47 (.c 0)) .skip) (.ite (.v 21) (.c 2) (.asg 47 (.c 1)) .skip))))
theorem cmp_ht (P : Prm) {W : ℕ} (hW : 3 < 2 ^ W) (m n : ℕ) (hm : m < 2 ^ W) (hn : n < 2 ^ W)
    (σ0 : ℕ → ℤ) (h40 : σ0 40 = m) (h21 : σ0 21 = n) :
    SHT W (CMP P) (· = σ0)
      (fun σ => (∀ a, a ≠ 45 → a ≠ 46 → a ≠ 47 → σ a = σ0 a) ∧ σ 47 = indZ (m < M0 P ∨ n ≤ 2))
      (CMP P).cost := by
  have nok : ∀ x : ℕ, x < 2 ^ W → ((x : ℤ)).natAbs < 2 ^ W := fun x hx => by
    rw [Int.natAbs_natCast]; exact hx
  have c1 : Int.natAbs 1 < 2 ^ W := by rw [show Int.natAbs 1 = 1 from rfl]; omega
  have c2 : Int.natAbs 2 < 2 ^ W := by rw [show Int.natAbs 2 = 2 from rfl]; omega
  have c0 : Int.natAbs 0 < 2 ^ W := by rw [show Int.natAbs 0 = 0 from rfl]; omega
  have hA : ∀ σ1 : ℕ → ℤ, σ1 = Function.update σ0 45 (m : ℤ) →
      SHT W (.asg 47 (.c 1)) (· = σ1)
      (fun σ => (∀ a, a ≠ 45 → a ≠ 46 → a ≠ 47 → σ a = σ0 a) ∧ σ 45 = (m : ℤ) ∧ σ 47 = 1)
      (St.cost (.asg 47 (.c 1))) := by
    rintro σ1 rfl
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ le_rfl
    rintro σ rfl
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by norm_num, c1, ?_, ?_, ?_⟩
    · intro a h1 h2 h3
      rw [Function.update_of_ne h3, Function.update_of_ne h1]
    · rw [Function.update_of_ne (by norm_num), Function.update_self]
    · rw [Function.update_self]
  have hA0 : SHT W (.asg 45 (.v 40)) (· = σ0) (· = Function.update σ0 45 (m : ℤ))
      (St.cost (.asg 45 (.v 40))) :=
    sht_asg_eq (by norm_num) (by simp [Ex.depth]) (by simp [Ex.ok]) (by simp [Ex.eval, h40])
  have hM : M0 P - 1 < 2 ^ M0 P := by
    have := Nat.lt_two_pow_self (n := M0 P); omega
  have hfin : ∀ σ1 : ℕ → ℤ, (∀ a, a ≠ 45 → a ≠ 46 → a ≠ 47 → σ1 a = σ0 a) →
      σ1 45 = ((m / 2 ^ M0 P : ℕ) : ℤ) →
      σ1 47 = indZ (m % 2 ^ M0 P ≤ (M0 P - 1) % 2 ^ M0 P) →
      SHT W (.seq (.ite (.c 1) (.v 45) (.asg 47 (.c 0)) .skip) (.ite (.v 21) (.c 2) (.asg 47 (.c 1)) .skip))
        (· = σ1)
        (fun σ => (∀ a, a ≠ 45 → a ≠ 46 → a ≠ 47 → σ a = σ0 a) ∧ σ 47 = indZ (m < M0 P ∨ n ≤ 2))
        (St.cost (.seq (.ite (.c 1) (.v 45) (.asg 47 (.c 0)) .skip)
          (.ite (.v 21) (.c 2) (.asg 47 (.c 1)) .skip))) := by
    intro σ1 hfr h45 h47
    have h21' : σ1 21 = n := by rw [hfr 21 (by norm_num) (by norm_num) (by norm_num), h21]
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ le_rfl
    rintro σ rfl
    have hmod : (M0 P - 1) % 2 ^ M0 P = M0 P - 1 := Nat.mod_eq_of_lt hM
    have hM2 := M0_ge_two P
    simp only [wp, Ex.ok, Ex.eval, h45]
    refine ⟨c1, by norm_num, ?_, ?_⟩
    · intro hle
      have hge : 1 ≤ m / 2 ^ M0 P := by exact_mod_cast hle
      have hmge : 2 ^ M0 P ≤ m := by
        have := (Nat.le_div_iff_mul_le (by positivity)).1 hge; omega
      refine ⟨by norm_num, c0, ?_⟩
      simp only [Function.update_of_ne (show (21:ℕ) ≠ 47 by norm_num), h21']
      refine ⟨by norm_num, c2, ?_, ?_⟩
      · intro hn2
        refine ⟨by norm_num, c1, fun a h1 h2 h3 => ?_, ?_⟩
        · rw [Function.update_of_ne h3, Function.update_of_ne h3]; exact hfr a h1 h2 h3
        · rw [Function.update_self]; unfold indZ; rw [if_pos (Or.inr (by exact_mod_cast hn2))]
      · intro hn2
        refine ⟨fun a h1 h2 h3 => ?_, ?_⟩
        · rw [Function.update_of_ne h3]; exact hfr a h1 h2 h3
        · rw [Function.update_self]; unfold indZ
          rw [if_neg]
          rintro (h | h)
          · have := Nat.lt_two_pow_self (n := M0 P); omega
          · exact hn2 (by exact_mod_cast h)
    · intro hlt
      have h0 : m / 2 ^ M0 P = 0 := by
        by_contra hne
        apply hlt
        have : 1 ≤ m / 2 ^ M0 P := Nat.pos_of_ne_zero hne
        exact_mod_cast this
      have hmlt : m < 2 ^ M0 P := by
        rcases Nat.lt_or_ge m (2 ^ M0 P) with h | h
        · exact h
        · exfalso; have := Nat.div_pos h (by positivity); omega
      have hmm : m % 2 ^ M0 P = m := Nat.mod_eq_of_lt hmlt
      rw [hmm, hmod] at h47
      simp only [h21']
      refine ⟨by norm_num, c2, ?_, ?_⟩
      · intro hn2
        refine ⟨by norm_num, c1, fun a h1 h2 h3 => ?_, ?_⟩
        · rw [Function.update_of_ne h3]; exact hfr a h1 h2 h3
        · rw [Function.update_self]; unfold indZ; rw [if_pos (Or.inr (by exact_mod_cast hn2))]
      · intro hn2
        refine ⟨fun a h1 h2 h3 => hfr a h1 h2 h3, ?_⟩
        rw [h47]; unfold indZ
        have hn2' : ¬ n ≤ 2 := fun h => hn2 (by exact_mod_cast h)
        by_cases hc : m ≤ M0 P - 1
        · rw [if_pos hc, if_pos (Or.inl (by omega))]
        · rw [if_neg hc, if_neg]
          rintro (h | h) <;> omega
  refine SHT.seq hA0 ?_
  apply SHT.of_forall3
  intro σa hσa
  refine SHT.seq (hA σa hσa) ?_
  apply SHT.of_forall3
  rintro σ1 ⟨hfr1, h45, h47⟩
  refine SHT.seq (csteps_ht hW (M0 P - 1) m hm (M0 P) σ1 h45 h47) ?_
  apply SHT.of_forall3
  rintro σ2 ⟨hfr2, h45', h47'⟩
  exact hfin σ2 (fun a h1 h2 h3 => (hfr2 a h1 h2 h3).trans (hfr1 a h1 h2 h3)) h45' h47'
def FrS (X : ℕ → Prop) (σ0 σ : ℕ → ℤ) : Prop := ∀ a, ¬ X a → σ a = σ0 a
theorem upd_lo {σ : ℕ → ℤ} {b a : ℕ} {z : ℤ} (h : a < b) : Function.update σ b z a = σ a :=
  Function.update_of_ne (by omega) _ _
theorem rg_ge98 (P : Prm) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 98 ≤ rg P n k := by
  have := rg0_ge P n
  have := rg_mono P n (Nat.zero_le k)
  nlinarith
theorem n_le_NB (P : Prm) (n STEP : ℕ) : n ≤ NBmax P n STEP := by
  have := n_le_SZ P n
  have := rg21_le P n STEP
  have := rg_mono P n (show 1 ≤ 21 by norm_num)
  rw [rg_succ] at this
  omega
def BODY1 : St :=
  .seq (.asg 44 (.rd (adr 2 43))) (.seq (.wr (adr 10 43) (.v 44)) (.seq (.wr (adr 11 43) (.c 0))
    (.seq (.wr (adr 12 43) (.c 0)) (.asg 40 (.add (.v 40) (.v 44))))))
theorem body1_ht {P : Prm} {W n STEP : ℕ} (hw : WOK P n STEP W) (σ : ℕ → ℤ)
    (h29 : σ 29 = SZ P n) (h30 : σ 30 = rg P n 0) (j : ℕ) (hj : j < n) (h43 : σ 43 = j)
    (c : ℕ) (hc : c ≤ j) (h40 : σ 40 = c) (x : ℤ) (hx : σ (rg P n 2 + j) = x)
    (hx01 : x = 0 ∨ x = 1) :
    SHT W BODY1 (· = σ) (· = Function.update (Function.update (Function.update (Function.update
      (Function.update σ 44 x) (rg P n 10 + j) x) (rg P n 11 + j) 0) (rg P n 12 + j) 0) 40 (c + x))
      BODY1.cost := by
  have hn1 : 1 ≤ n := by omega
  have g := fun k => rg_ge98 P hn1 k
  have hNB := n_le_NB P n STEP
  have c0 : Int.natAbs 0 < 2 ^ W := by rw [show Int.natAbs 0 = 0 from rfl]; exact Nat.two_pow_pos W
  obtain ⟨ok2, ev2⟩ := adr_spec hw σ h29 h30 2 43 j (by norm_num) (by norm_num) h43 hj
  refine SHT.seq (sht_asg_eq (z := x) (by norm_num) (by simp [Ex.depth, adr_depth])
    ⟨ok2, by rw [ev2]; have := g 2; push_cast; omega⟩ (by simp only [Ex.eval, ev2, Int.toNat_natCast, hx])) ?_
  apply SHT.of_forall3; rintro σ1 rfl
  have e29 : ∀ (b : ℕ) (z : ℤ) (τ : ℕ → ℤ), 98 ≤ b → Function.update τ b z 29 = τ 29 :=
    fun b z τ hb => upd_lo (by omega)
  have e30 : ∀ (b : ℕ) (z : ℤ) (τ : ℕ → ℤ), 98 ≤ b → Function.update τ b z 30 = τ 30 :=
    fun b z τ hb => upd_lo (by omega)
  have e43 : ∀ (b : ℕ) (z : ℤ) (τ : ℕ → ℤ), 98 ≤ b → Function.update τ b z 43 = τ 43 :=
    fun b z τ hb => upd_lo (by omega)
  have e40 : ∀ (b : ℕ) (z : ℤ) (τ : ℕ → ℤ), 98 ≤ b → Function.update τ b z 40 = τ 40 :=
    fun b z τ hb => upd_lo (by omega)
  have e44 : ∀ (b : ℕ) (z : ℤ) (τ : ℕ → ℤ), 98 ≤ b → Function.update τ b z 44 = τ 44 :=
    fun b z τ hb => upd_lo (by omega)
  have s29 : Function.update σ 44 x 29 = SZ P n := by rw [upd_lo (by norm_num), h29]
  have s30 : Function.update σ 44 x 30 = rg P n 0 := by rw [upd_lo (by norm_num), h30]
  have s43 : Function.update σ 44 x 43 = j := by rw [upd_lo (by norm_num), h43]
  obtain ⟨ok10, ev10⟩ := adr_spec hw _ s29 s30 10 43 j (by norm_num) (by norm_num) s43 hj
  refine SHT.seq (sht_wr_eq (z := x) (by simp [adr_depth]) (by simp [Ex.depth]) ok10
    (by simp [Ex.ok]) ev10 (by have := g 10; omega) (by simp [Ex.eval])) ?_
  apply SHT.of_forall3; rintro σ2 rfl
  have t29 := (e29 (rg P n 10 + j) x _ (by have := g 10; omega)).trans s29
  have t30 := (e30 (rg P n 10 + j) x _ (by have := g 10; omega)).trans s30
  have t43 := (e43 (rg P n 10 + j) x _ (by have := g 10; omega)).trans s43
  obtain ⟨ok11, ev11⟩ := adr_spec hw _ t29 t30 11 43 j (by norm_num) (by norm_num) t43 hj
  refine SHT.seq (sht_wr_eq (z := 0) (by simp [adr_depth]) (by simp [Ex.depth]) ok11
    (by simp [Ex.ok, c0]) ev11 (by have := g 11; omega) (by simp [Ex.eval])) ?_
  apply SHT.of_forall3; rintro σ3 rfl
  have u29 := (e29 (rg P n 11 + j) 0 _ (by have := g 11; omega)).trans t29
  have u30 := (e30 (rg P n 11 + j) 0 _ (by have := g 11; omega)).trans t30
  have u43 := (e43 (rg P n 11 + j) 0 _ (by have := g 11; omega)).trans t43
  obtain ⟨ok12, ev12⟩ := adr_spec hw _ u29 u30 12 43 j (by norm_num) (by norm_num) u43 hj
  refine SHT.seq (sht_wr_eq (z := 0) (by simp [adr_depth]) (by simp [Ex.depth]) ok12
    (by simp [Ex.ok, c0]) ev12 (by have := g 12; omega) (by simp [Ex.eval])) ?_
  apply SHT.of_forall3; rintro σ4 rfl
  have v40 : Function.update (Function.update (Function.update (Function.update σ 44 x)
      (rg P n 10 + j) x) (rg P n 11 + j) 0) (rg P n 12 + j) 0 40 = c := by
    rw [e40 _ _ _ (by have := g 12; omega), e40 _ _ _ (by have := g 11; omega),
      e40 _ _ _ (by have := g 10; omega), upd_lo (by norm_num), h40]
  have v44 : Function.update (Function.update (Function.update (Function.update σ 44 x)
      (rg P n 10 + j) x) (rg P n 11 + j) 0) (rg P n 12 + j) 0 44 = x := by
    rw [e44 _ _ _ (by have := g 12; omega), e44 _ _ _ (by have := g 11; omega),
      e44 _ _ _ (by have := g 10; omega), Function.update_self]
  apply sht_asg_eq (by norm_num) (by simp [Ex.depth])
  · simp only [Ex.ok, Ex.eval, v40, v44]
    refine ⟨by norm_num, by norm_num, ?_⟩
    rcases hx01 with h | h <;> subst h
    · rw [add_zero, Int.natAbs_natCast]; exact lt_of_WOK hw (by omega)
    · rw [show (c : ℤ) + 1 = ((c + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      exact lt_of_WOK hw (by omega)
  · simp only [Ex.eval, v40, v44]
def X1 (P : Prm) (n : ℕ) (a : ℕ) : Prop := (40 ≤ a ∧ a < 48) ∨ (rg P n 10 ≤ a ∧ a < rg P n 13)
def INITF (P : Prm) : St :=
  .seq (.asg 40 (.c 0)) (.seq (St.forL 43 (.v 21) BODY1)
    (.seq (.asg 41 (.c 0)) (.seq (.asg 42 (.c 0)) (CMP P))))
def TI (P : Prm) (n : ℕ) : ℕ :=
  2 + (forCost n 1 BODY1.cost + (2 + (2 + (CMP P).cost)))
def I1 (P : Prm) (n : ℕ) (V : Finset (Fin n)) (σ0 σ : ℕ → ℤ) : Prop :=
  FrS (X1 P n) σ0 σ ∧ σ 40 = V.card ∧ IsSet σ (rg P n 10) n V ∧ IsSet σ (rg P n 11) n ∅ ∧
    IsSet σ (rg P n 12) n ∅ ∧ σ 41 = 0 ∧ σ 42 = 0 ∧ σ 47 = indZ (V.card < M0 P ∨ n ≤ 2)
theorem rg_facts (P : Prm) (n : ℕ) :
    rg P n 3 = rg P n 2 + SZ P n ∧ rg P n 10 = rg P n 3 + 7 * SZ P n ∧
    rg P n 11 = rg P n 10 + SZ P n ∧ rg P n 12 = rg P n 11 + SZ P n ∧
    rg P n 13 = rg P n 12 + SZ P n ∧ rg P n 2 = rg P n 0 + 2 * SZ P n := by
  refine ⟨rg_succ P n 2, ?_, rg_succ P n 10, rg_succ P n 11, rg_succ P n 12, rg_eq P n 2⟩
  rw [rg_eq P n 10, rg_eq P n 3]; ring
theorem initf_ht (P : Prm) {W n STEP : ℕ} (hw : WOK P n STEP W) (V : Finset (Fin n))
    (σ0 : ℕ → ℤ) (hn1 : 1 ≤ n) (h21 : σ0 21 = n) (h29 : σ0 29 = SZ P n)
    (h30 : σ0 30 = rg P n 0) (hv : IsSet σ0 (rg P n 2) n V) :
    SHT W (INITF P) (· = σ0) (I1 P n V σ0) (TI P n) := by
  have hNB := n_le_NB P n STEP
  have g0 := rg_ge98 P hn1 0
  have hSZ := n_le_SZ P n
  obtain ⟨r3, r10, r11, r12, r13, r2⟩ := rg_facts P n
  have hv' := (isSet_iff σ0 _ n V).1 hv
  have hW3 : 3 < 2 ^ W := lt_of_WOK hw (by have := rg21_le P n STEP; have := rg_ge98 P hn1 21; omega)
  have hnW : n + 2 < 2 ^ W := by
    have h1 := rg21_le P n STEP
    have h2 := rg_mono P n (show 1 ≤ 21 by norm_num)
    rw [rg_succ] at h2
    exact lt_of_WOK hw (by omega)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => FrS (X1 P n) σ0 σ ∧ j ≤ n ∧
    (∀ j' < j, σ (rg P n 10 + j') = indZ (memF V j') ∧ σ (rg P n 11 + j') = 0 ∧
      σ (rg P n 12 + j') = 0) ∧ σ 40 = (((Finset.range j).filter (memF V)).card : ℤ)
  have hX40 : X1 P n 40 := Or.inl ⟨by norm_num, by norm_num⟩
  have hX43 : X1 P n 43 := Or.inl ⟨by norm_num, by norm_num⟩
  have hX44 : X1 P n 44 := Or.inl ⟨by norm_num, by norm_num⟩
  have hnX : ∀ a, a < 40 → ¬ X1 P n a := fun a ha h => by
    rcases h with h | h <;> omega
  have hloop := SHT.forL (W := W) (i := 43) (hi := .v 21) (body := BODY1)
    (P := (· = Function.update σ0 40 0)) n Inv (Tb := BODY1.cost) (by norm_num)
    (by simp [Ex.depth]) hnW
    (by
      rintro σ rfl
      refine ⟨fun a ha => ?_, Nat.zero_le _, fun j' hj' => absurd hj' (Nat.not_lt_zero _), ?_⟩
      · rw [Function.update_of_ne (fun e => ha (by rw [e]; exact hX43)),
          Function.update_of_ne (fun e => ha (by rw [e]; exact hX40))]
      · rw [Function.update_of_ne (by norm_num), Function.update_self]; simp)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by
      simp only [Ex.eval]; rw [hI.1 21 (hnX 21 (by norm_num)), h21]⟩)
    (fun j σ z hI => by
      refine ⟨fun a ha => ?_, hI.2.1, fun j' hj' => ?_, ?_⟩
      · rw [Function.update_of_ne (fun e => ha (by rw [e]; exact hX43))]; exact hI.1 a ha
      · have := hI.2.2.1 j' hj'
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact this
      · rw [Function.update_of_ne (by norm_num)]; exact hI.2.2.2)
    (fun j hj => by
      apply SHT.of_forall3
      rintro σ ⟨⟨hfr, hjn, hcells, h40⟩, h43⟩
      have s29 : σ 29 = SZ P n := by rw [hfr 29 (hnX 29 (by norm_num)), h29]
      have s30 : σ 30 = rg P n 0 := by rw [hfr 30 (hnX 30 (by norm_num)), h30]
      have hx : σ (rg P n 2 + j) = indZ (memF V j) := by
        rw [hfr _ (fun h => by rcases h with h | h <;> omega)]; exact hv' j hj
      have hx01 : indZ (memF V j) = 0 ∨ indZ (memF V j) = 1 := by
        unfold indZ; split_ifs <;> simp
      have hc := card_filter_range_le (memF V) j
      refine (body1_ht hw σ s29 s30 j hj h43 _ hc h40 _ hx hx01).mono (fun _ h => h) ?_ le_rfl
      rintro σ' rfl
      refine ⟨⟨fun a ha => ?_, by omega, fun j' hj' => ?_, ?_⟩, ?_⟩
      · have h1 : a ≠ 40 := fun e => ha (e ▸ hX40)
        have h2 : a ≠ 44 := fun e => ha (e ▸ hX44)
        have h3 : ¬ (rg P n 10 ≤ a ∧ a < rg P n 13) := fun h => ha (Or.inr h)
        rw [Function.update_of_ne h1, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne h2]
        exact hfr a ha
      · rcases Nat.lt_or_ge j' j with hlt | hge
        · obtain ⟨c1, c2, c3⟩ := hcells j' hlt
          refine ⟨?_, ?_, ?_⟩
          · simp (disch := omega) only [Function.update_of_ne]; exact c1
          · simp (disch := omega) only [Function.update_of_ne]; exact c2
          · simp (disch := omega) only [Function.update_of_ne]; exact c3
        · have hjj : j' = j := by omega
          subst hjj
          refine ⟨?_, ?_, ?_⟩
          · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
          · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
          · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · rw [Function.update_self, card_filter_range_succ]
        unfold indZ; split_ifs <;> push_cast <;> ring
      · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by norm_num), h43])
  have h40 : SHT W (.asg 40 (.c 0)) (· = σ0) (· = Function.update σ0 40 0) (St.cost (.asg 40 (.c 0))) :=
    sht_asg_eq (by norm_num) (by simp [Ex.depth]) (by simp [Ex.ok]) (by simp [Ex.eval])
  suffices hrest : SHT W (.seq (.asg 41 (.c 0)) (.seq (.asg 42 (.c 0)) (CMP P)))
      (fun σ => Inv n σ ∧ σ 43 = n) (I1 P n V σ0)
      (St.cost (.asg 41 (.c 0)) + (St.cost (.asg 42 (.c 0)) + (CMP P).cost)) from
    SHT.cost_le (SHT.seq h40 (SHT.seq hloop hrest)) (le_of_eq (by simp only [TI, St.cost, Ex.size]))
  apply SHT.of_forall3
  rintro σ1 ⟨⟨hfr, _, hcells, hc⟩, _⟩
  have h41 : SHT W (.asg 41 (.c 0)) (· = σ1) (· = Function.update σ1 41 0) (St.cost (.asg 41 (.c 0))) :=
    sht_asg_eq (by norm_num) (by simp [Ex.depth]) (by simp [Ex.ok]) (by simp [Ex.eval])
  refine SHT.seq h41 ?_
  apply SHT.of_forall3; rintro σ2 rfl
  have h42 : SHT W (.asg 42 (.c 0)) (· = Function.update σ1 41 0)
      (· = Function.update (Function.update σ1 41 0) 42 0) (St.cost (.asg 42 (.c 0))) :=
    sht_asg_eq (by norm_num) (by simp [Ex.depth]) (by simp [Ex.ok]) (by simp [Ex.eval])
  refine SHT.seq h42 ?_
  apply SHT.of_forall3; rintro σ3 rfl
  have hcard : ((Finset.range n).filter (memF V)).card = V.card := card_filter_memF V
  have e40 : Function.update (Function.update σ1 41 0) 42 0 40 = V.card := by
    rw [upd_lo (by norm_num), upd_lo (by norm_num), hc, hcard]
  have e21 : Function.update (Function.update σ1 41 0) 42 0 21 = n := by
    rw [upd_lo (by norm_num), upd_lo (by norm_num), hfr 21 (hnX 21 (by norm_num)), h21]
  have hVn : V.card ≤ n := by
    calc V.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ V
      _ = n := Finset.card_fin n
  refine (cmp_ht P hW3 V.card n (by omega) (by omega) _ e40 e21).mono (fun _ h => h) ?_ le_rfl
  rintro σ ⟨hfr2, h47⟩
  have hX45 : ∀ a, a = 45 ∨ a = 46 ∨ a = 47 → X1 P n a := by
    rintro a (h | h | h) <;> subst h <;> exact Or.inl ⟨by norm_num, by norm_num⟩
  have hfrA : ∀ a, (a < 40 ∨ 48 ≤ a) → σ a = σ1 a := fun a ha => by
    rw [hfr2 a (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, h47⟩
  · have : a < 40 ∨ 48 ≤ a := by
      by_contra hh; exact ha (Or.inl ⟨by omega, by omega⟩)
    rw [hfrA a this]; exact hfr a ha
  · rw [hfr2 40 (by norm_num) (by norm_num) (by norm_num), e40]
  · rw [isSet_iff]; intro j hj
    rw [hfrA _ (by omega)]; exact (hcells j hj).1
  · rw [isSet_iff]; intro j hj
    rw [hfrA _ (by omega)]; unfold indZ memF; simp [(hcells j hj).2.1]
  · rw [isSet_iff]; intro j hj
    rw [hfrA _ (by omega)]; unfold indZ memF; simp [(hcells j hj).2.2]
  · rw [hfr2 41 (by norm_num) (by norm_num) (by norm_num), upd_lo (by norm_num),
      Function.update_self]
  · rw [hfr2 42 (by norm_num) (by norm_num) (by norm_num), Function.update_self]
theorem ne_addr_lo {b j a : ℕ} (h : a < b) : b + j ≠ a := by omega
theorem lo_ne_addr {b j a : ℕ} (h : a < b) : a ≠ b + j := by omega
theorem ne_addr_off {b j j' : ℕ} (h : j' ≠ j) : b + j' ≠ b + j := by omega
theorem ne_of_notin {a b c j : ℕ} (h : ¬ (b ≤ a ∧ a < c)) (hj : b + j < c) : a ≠ b + j := by omega
def XS (P : Prm) (n : ℕ) (a : ℕ) : Prop := a = 26 ∨ (40 ≤ a ∧ a < 48) ∨ (rg P n 5 ≤ a ∧ a < rg P n 6)
def BODYS : St :=
  .seq (.asg 44 (.rd (adr 2 43))) (.seq (.wr (adr 5 43) (.c 0))
    (.ite (.c 1) (.sub (.v 44) (.v 45)) (.seq (.wr (adr 5 43) (.c 1)) (.asg 45 (.c 1))) .skip))
def SINGLE : St := .seq (.asg 45 (.c 0)) (.seq (St.forL 43 (.v 21) BODYS) (.asg 26 (.c 1)))
def TSI (n : ℕ) : ℕ := 2 + (forCost n 1 BODYS.cost + 2)
def BODYU : St := .wr (adr 5 43) (.rd (adr 12 43))
def USE_U : St := .seq (St.forL 43 (.v 21) BODYU) (.asg 26 (.c 1))
def TU (n : ℕ) : ℕ := forCost n 1 BODYU.cost + 2
theorem rg_facts5 (P : Prm) (n : ℕ) :
    rg P n 6 = rg P n 5 + SZ P n ∧ rg P n 5 = rg P n 2 + 3 * SZ P n ∧
    rg P n 12 = rg P n 6 + 6 * SZ P n ∧ rg P n 2 = rg P n 0 + 2 * SZ P n := by
  refine ⟨rg_succ P n 5, ?_, ?_, rg_eq P n 2⟩
  · rw [rg_eq P n 5, rg_eq P n 2]; ring
  · rw [rg_eq P n 12, rg_eq P n 6]; ring
theorem cond_single {n : ℕ} (V : Finset (Fin n)) (hne : V.Nonempty) (j : ℕ) :
    (1 ≤ indZ (memF V j) - indZ ((V.min' hne).val < j)) ↔ j = (V.min' hne).val := by
  have hmin : ∀ j, memF V j → (V.min' hne).val ≤ j := fun j ⟨h, hm⟩ => by
    have := Finset.min'_le V ⟨j, h⟩ hm
    exact this
  have hmem : memF V (V.min' hne).val := ⟨(V.min' hne).isLt, by simpa using Finset.min'_mem V hne⟩
  unfold indZ
  by_cases h1 : memF V j <;> by_cases h2 : (V.min' hne).val < j <;> simp only [h1, h2, if_true, if_false]
  · constructor <;> intro h <;> omega
  · have := hmin j h1; constructor <;> intro h <;> omega
  · constructor
    · intro h; norm_num at h
    · intro h; omega
  · constructor
    · intro h; norm_num at h
    · intro h; subst h; exact absurd hmem h1
theorem single_ht (P : Prm) {W n STEP : ℕ} (hw : WOK P n STEP W) (V : Finset (Fin n))
    (hne : V.Nonempty) (σ0 : ℕ → ℤ) (hn1 : 1 ≤ n) (h21 : σ0 21 = n) (h29 : σ0 29 = SZ P n)
    (h30 : σ0 30 = rg P n 0) (hv : IsSet σ0 (rg P n 2) n V) :
    SHT W SINGLE (· = σ0)
      (fun σ => FrS (XS P n) σ0 σ ∧ σ 26 = 1 ∧ IsSet σ (rg P n 5) n {V.min' hne}) (TSI n) := by
  have hNB := n_le_NB P n STEP
  have g0 := rg_ge98 P hn1 0
  have hSZ := n_le_SZ P n
  obtain ⟨r6, r5, r12, r2⟩ := rg_facts5 P n
  have hv' := (isSet_iff σ0 _ n V).1 hv
  have hnW : n + 2 < 2 ^ W := by
    have h1 := rg21_le P n STEP
    have h2 := rg_mono P n (show 1 ≤ 21 by norm_num)
    rw [rg_succ] at h2
    exact lt_of_WOK hw (by omega)
  have c0 : Int.natAbs 0 < 2 ^ W := by rw [show Int.natAbs 0 = 0 from rfl]; omega
  have c1 : Int.natAbs 1 < 2 ^ W := by rw [show Int.natAbs 1 = 1 from rfl]; omega
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = (V.min' hne).val := ⟨_, rfl⟩
  have hW0 : W ≠ 0 := by rintro rfl; simp at hnW
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => FrS (XS P n) σ0 σ ∧ j ≤ n ∧
    (∀ j' < j, σ (rg P n 5 + j') = indZ (j' = m0)) ∧ σ 45 = indZ (m0 < j)
  have hX : ∀ a, 40 ≤ a → a < 48 → XS P n a := fun a h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)
  have hnX : ∀ a, a < 26 → ¬ XS P n a := fun a ha h => by
    rcases h with h | h | h <;> omega
  have hloop := SHT.forL (W := W) (i := 43) (hi := .v 21) (body := BODYS)
    (P := (· = Function.update σ0 45 0)) n Inv (Tb := BODYS.cost) (by norm_num)
    (by simp [Ex.depth]) hnW
    (by
      rintro σ rfl
      refine ⟨fun a ha => ?_, Nat.zero_le _, fun j' hj' => absurd hj' (Nat.not_lt_zero _), ?_⟩
      · rw [Function.update_of_ne (fun e => ha (by rw [e]; exact hX 43 (by norm_num) (by norm_num))),
          Function.update_of_ne (fun e => ha (by rw [e]; exact hX 45 (by norm_num) (by norm_num)))]
      · rw [Function.update_of_ne (by norm_num), Function.update_self]; unfold indZ; simp)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by
      simp only [Ex.eval]; rw [hI.1 21 (hnX 21 (by norm_num)), h21]⟩)
    (fun j σ z hI => by
      refine ⟨fun a ha => ?_, hI.2.1, fun j' hj' => ?_, ?_⟩
      · rw [Function.update_of_ne (fun e => ha (by rw [e]; exact hX 43 (by norm_num) (by norm_num)))]
        exact hI.1 a ha
      · rw [Function.update_of_ne (by omega)]; exact hI.2.2.1 j' hj'
      · rw [Function.update_of_ne (by norm_num)]; exact hI.2.2.2)
    (fun j hj => by
      apply SHT.of_forall3
      rintro σ ⟨⟨hfr, hjn, hcells, h45⟩, h43⟩
      have s29 : σ 29 = SZ P n := by rw [hfr 29 (by
        intro hh; rcases hh with hh | hh | hh <;> omega), h29]
      have s30 : σ 30 = rg P n 0 := by rw [hfr 30 (by
        intro hh; rcases hh with hh | hh | hh <;> omega), h30]
      have hx : σ (rg P n 2 + j) = indZ (memF V j) := by
        rw [hfr _ (fun h => by rcases h with h | h | h <;> omega)]; exact hv' j hj
      obtain ⟨ok2, ev2⟩ := adr_spec hw σ s29 s30 2 43 j (by norm_num) (by norm_num) h43 hj
      refine SHT.seq (sht_asg_eq (z := indZ (memF V j)) (by norm_num) (by simp [Ex.depth, adr_depth])
        ⟨ok2, by rw [ev2]; push_cast; omega⟩
        (by simp only [Ex.eval, ev2, Int.toNat_natCast, hx])) ?_
      apply SHT.of_forall3; rintro σ1 rfl
      have t29 : Function.update σ 44 (indZ (memF V j)) 29 = SZ P n := by rw [upd_lo (by norm_num), s29]
      have t30 : Function.update σ 44 (indZ (memF V j)) 30 = rg P n 0 := by rw [upd_lo (by norm_num), s30]
      have t43 : Function.update σ 44 (indZ (memF V j)) 43 = j := by rw [upd_lo (by norm_num), h43]
      obtain ⟨ok5, ev5⟩ := adr_spec hw _ t29 t30 5 43 j (by norm_num) (by norm_num) t43 hj
      refine SHT.seq (sht_wr_eq (z := 0) (by simp [adr_depth]) (by simp [Ex.depth]) ok5
        (by simp [Ex.ok, c0]) ev5 (by omega) (by simp [Ex.eval])) ?_
      apply SHT.of_forall3; rintro σ2 rfl
      apply SHT.of_wp (by simp [St.dok, Ex.depth, adr_depth]) _ le_rfl
      rintro τ rfl
      have w29 : Function.update (Function.update σ 44 (indZ (memF V j))) (rg P n 5 + j) 0 29 = SZ P n := by
        rw [upd_lo (by omega), t29]
      have w30 : Function.update (Function.update σ 44 (indZ (memF V j))) (rg P n 5 + j) 0 30 = rg P n 0 := by
        rw [upd_lo (by omega), t30]
      have w43 : Function.update (Function.update σ 44 (indZ (memF V j))) (rg P n 5 + j) 0 43 = j := by
        rw [upd_lo (by omega), t43]
      have w44 : Function.update (Function.update σ 44 (indZ (memF V j))) (rg P n 5 + j) 0 44 =
          indZ (memF V j) := by rw [upd_lo (by omega), Function.update_self]
      have w45 : Function.update (Function.update σ 44 (indZ (memF V j))) (rg P n 5 + j) 0 45 =
          indZ (m0 < j) := by rw [upd_lo (by omega), Function.update_of_ne (by norm_num), h45]
      obtain ⟨ok5', ev5'⟩ := adr_spec hw _ w29 w30 5 43 j (by norm_num) (by norm_num) w43 hj
      have hj5 : rg P n 5 + j < rg P n 6 := rg_add_lt P n hj
      have h45lt : 45 < rg P n 5 := by omega
      have h44lt : 44 < rg P n 5 := by omega
      have h43lt : 43 < rg P n 5 := by omega
      have hb01 : ∀ p : Prop, indZ p = 0 ∨ indZ p = 1 := fun p => by
        unfold indZ; by_cases hp : p
        · rw [if_pos hp]; right; rfl
        · rw [if_neg hp]; left; rfl
      simp only [wp, Ex.ok, Ex.eval, w44, w45]
      refine ⟨c1, ⟨by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
      · rcases hb01 (memF V j) with h | h <;> rcases hb01 (m0 < j) with h' | h' <;> rw [h, h'] <;>
          simp <;> omega
      · intro hcond
        have hjm : j = m0 := by rw [hm0]; exact (cond_single V hne j).1 (by rw [← hm0]; exact hcond)
        refine ⟨ok5', by simp [Ex.ok, hW0], by rw [ev5']; push_cast; omega, by norm_num, c1, ?_⟩
        rw [ev5', Int.toNat_natCast]
        refine ⟨⟨fun a ha => ?_, hj, fun j' hj' => ?_, ?_⟩, ?_⟩
        · have h1 : a ≠ 45 := fun e => ha (by rw [e]; exact hX 45 (by norm_num) (by norm_num))
          have h2 : a ≠ 44 := fun e => ha (by rw [e]; exact hX 44 (by norm_num) (by norm_num))
          have h3 : ¬ (rg P n 5 ≤ a ∧ a < rg P n 6) := fun h => ha (Or.inr (Or.inr h))
          rw [Function.update_of_ne h1, Function.update_of_ne (ne_of_notin h3 hj5),
            Function.update_of_ne (ne_of_notin h3 hj5), Function.update_of_ne h2]
          exact hfr a ha
        · rcases Nat.lt_or_ge j' j with hlt | hge
          · have hne : j' ≠ j := Nat.ne_of_lt hlt
            rw [Function.update_of_ne (ne_addr_lo h45lt),
              Function.update_of_ne (ne_addr_off hne),
              Function.update_of_ne (ne_addr_off hne),
              Function.update_of_ne (ne_addr_lo h44lt)]
            exact hcells j' hlt
          · have hjj : j' = j := Nat.le_antisymm (Nat.lt_succ_iff.mp hj') hge
            subst hjj
            rw [Function.update_of_ne (ne_addr_lo h45lt), Function.update_self]
            unfold indZ; rw [if_pos hjm]
        · rw [Function.update_self]; unfold indZ; rw [if_pos (by rw [hjm]; exact Nat.lt_succ_self _)]
        · rw [Function.update_of_ne (show (43:ℕ) ≠ 45 by norm_num),
            Function.update_of_ne (lo_ne_addr h43lt)]
          exact w43
      · intro hcond
        have hjm : j ≠ m0 := fun e => hcond (by rw [hm0]; exact (cond_single V hne j).2 (by rw [← hm0]; exact e))
        refine ⟨⟨fun a ha => ?_, hj, fun j' hj' => ?_, ?_⟩, w43⟩
        · have h2 : a ≠ 44 := fun e => ha (by rw [e]; exact hX 44 (by norm_num) (by norm_num))
          have h3 : ¬ (rg P n 5 ≤ a ∧ a < rg P n 6) := fun h => ha (Or.inr (Or.inr h))
          rw [Function.update_of_ne (ne_of_notin h3 hj5), Function.update_of_ne h2]
          exact hfr a ha
        · rcases Nat.lt_or_ge j' j with hlt | hge
          · have hne : j' ≠ j := Nat.ne_of_lt hlt
            rw [Function.update_of_ne (ne_addr_off hne),
              Function.update_of_ne (ne_addr_lo h44lt)]
            exact hcells j' hlt
          · have hjj : j' = j := Nat.le_antisymm (Nat.lt_succ_iff.mp hj') hge
            subst hjj
            rw [Function.update_self]
            unfold indZ; rw [if_neg hjm]
        · rw [w45]; unfold indZ
          by_cases hh : m0 < j
          · rw [if_pos hh, if_pos (Nat.lt_succ_of_lt hh)]
          · rw [if_neg hh, if_neg (fun h' => hjm (by
              rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h'' | h''
              · exact absurd h'' hh
              · exact h''.symm))])
  have h45 : SHT W (.asg 45 (.c 0)) (· = σ0) (· = Function.update σ0 45 0) (St.cost (.asg 45 (.c 0))) :=
    sht_asg_eq (by norm_num) (by simp [Ex.depth]) (by simp [Ex.ok]) (by simp [Ex.eval])
  suffices hrest : SHT W (.asg 26 (.c 1)) (fun σ => Inv n σ ∧ σ 43 = n)
      (fun σ => FrS (XS P n) σ0 σ ∧ σ 26 = 1 ∧ IsSet σ (rg P n 5) n {V.min' hne})
      (St.cost (.asg 26 (.c 1))) from
    SHT.cost_le (SHT.seq h45 (SHT.seq hloop hrest)) (le_of_eq (by simp only [TSI, St.cost, Ex.size]))
  apply SHT.asg (by simp [Ex.depth])
  rintro σ ⟨⟨hfr, _, hcells, _⟩, _⟩
  refine ⟨by norm_num, by simp [Ex.ok, hW0], fun a ha => ?_, by simp [Ex.eval], ?_⟩
  · rw [Function.update_of_ne (fun e => ha (Or.inl e))]; exact hfr a ha
  · rw [isSet_iff]; intro j hj
    rw [Function.update_of_ne (by omega), hcells j hj]
    unfold indZ memF
    congr 1; apply propext
    constructor
    · intro h; exact ⟨hj, by rw [Finset.mem_singleton]; ext; simp [h, hm0]⟩
    · rintro ⟨_, h⟩; rw [Finset.mem_singleton] at h; rw [hm0, ← h]
theorem useu_ht (P : Prm) {W n STEP : ℕ} (hw : WOK P n STEP W) (U : Finset (Fin n))
    (σ0 : ℕ → ℤ) (hn1 : 1 ≤ n) (h21 : σ0 21 = n) (h29 : σ0 29 = SZ P n)
    (h30 : σ0 30 = rg P n 0) (hu : IsSet σ0 (rg P n 12) n U) :
    SHT W USE_U (· = σ0)
      (fun σ => FrS (XS P n) σ0 σ ∧ σ 26 = 1 ∧ IsSet σ (rg P n 5) n U) (TU n) := by
  have hNB := n_le_NB P n STEP
  have g0 := rg_ge98 P hn1 0
  have hSZ := n_le_SZ P n
  obtain ⟨r6, r5, r12, r2⟩ := rg_facts5 P n
  have hu' := (isSet_iff σ0 _ n U).1 hu
  have hnW : n + 2 < 2 ^ W := by
    have h1 := rg21_le P n STEP
    have h2 := rg_mono P n (show 1 ≤ 21 by norm_num)
    rw [rg_succ] at h2
    exact lt_of_WOK hw (by omega)
  have c1 : Int.natAbs 1 < 2 ^ W := by rw [show Int.natAbs 1 = 1 from rfl]; omega
  have hW0 : W ≠ 0 := by rintro rfl; simp at hnW
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => FrS (XS P n) σ0 σ ∧ j ≤ n ∧
    (∀ j' < j, σ (rg P n 5 + j') = indZ (memF U j'))
  have hX43 : XS P n 43 := Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)
  have hnX : ∀ a, a < 40 → a ≠ 26 → ¬ XS P n a := fun a ha h26 h => by
    rcases h with h | h | h <;> omega
  have hloop := SHT.forL (W := W) (i := 43) (hi := .v 21) (body := BODYU)
    (P := (· = σ0)) n Inv (Tb := BODYU.cost) (by norm_num)
    (by simp [Ex.depth]) hnW
    (by
      rintro σ rfl
      refine ⟨fun a ha => ?_, Nat.zero_le _, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
      rw [Function.update_of_ne (fun e => ha (by rw [e]; exact hX43))])
    (fun j σ _ hI => ⟨by simp [Ex.ok], by
      simp only [Ex.eval]; rw [hI.1 21 (hnX 21 (by norm_num) (by norm_num)), h21]⟩)
    (fun j σ z hI => by
      refine ⟨fun a ha => ?_, hI.2.1, fun j' hj' => ?_⟩
      · rw [Function.update_of_ne (fun e => ha (by rw [e]; exact hX43))]
        exact hI.1 a ha
      · rw [Function.update_of_ne (by omega)]; exact hI.2.2 j' hj')
    (fun j hj => by
      apply SHT.of_forall3
      rintro σ ⟨⟨hfr, hjn, hcells⟩, h43⟩
      have s29 : σ 29 = SZ P n := by rw [hfr 29 (hnX 29 (by norm_num) (by norm_num)), h29]
      have s30 : σ 30 = rg P n 0 := by rw [hfr 30 (hnX 30 (by norm_num) (by norm_num)), h30]
      have hx : σ (rg P n 12 + j) = indZ (memF U j) := by
        rw [hfr _ (fun h => by rcases h with h | h | h <;> omega)]; exact hu' j hj
      obtain ⟨ok12, ev12⟩ := adr_spec hw σ s29 s30 12 43 j (by norm_num) (by norm_num) h43 hj
      obtain ⟨ok5, ev5⟩ := adr_spec hw σ s29 s30 5 43 j (by norm_num) (by norm_num) h43 hj
      refine (sht_wr_eq (a := adr 5 43) (v := .rd (adr 12 43)) (z := indZ (memF U j)) (by simp [adr_depth]) (by simp [Ex.depth, adr_depth])
        ok5 ⟨ok12, by rw [ev12]; push_cast; omega⟩ ev5 (by omega)
        (by simp only [Ex.eval, ev12, Int.toNat_natCast, hx])).mono (fun _ h => h) ?_ le_rfl
      rintro τ rfl
      refine ⟨⟨fun a ha => ?_, by omega, fun j' hj' => ?_⟩, ?_⟩
      · have h3 : ¬ (rg P n 5 ≤ a ∧ a < rg P n 6) := fun h => ha (Or.inr (Or.inr h))
        rw [Function.update_of_ne (by omega)]; exact hfr a ha
      · rcases Nat.lt_or_ge j' j with hlt | hge
        · rw [Function.update_of_ne (by omega)]; exact hcells j' hlt
        · have hjj : j' = j := by omega
          subst hjj; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), h43])
  suffices hrest : SHT W (.asg 26 (.c 1)) (fun σ => Inv n σ ∧ σ 43 = n)
      (fun σ => FrS (XS P n) σ0 σ ∧ σ 26 = 1 ∧ IsSet σ (rg P n 5) n U)
      (St.cost (.asg 26 (.c 1))) from
    SHT.cost_le (SHT.seq hloop hrest) (le_of_eq (by simp only [TU, St.cost, Ex.size]))
  apply SHT.asg (by simp [Ex.depth])
  rintro σ ⟨⟨hfr, _, hcells⟩, _⟩
  refine ⟨by norm_num, by simp [Ex.ok, hW0], fun a ha => ?_, by simp [Ex.eval], ?_⟩
  · rw [Function.update_of_ne (fun e => ha (Or.inl e))]; exact hfr a ha
  · rw [isSet_iff]; intro j hj
    rw [Function.update_of_ne (by omega), hcells j hj]
def AFTERg (P : Prm) : PS :=
  .ite (.c 2) (.v 42) (.st .skip)
    (.ite (.div (.add (.v 40) (.c 3)) (.c 4)) (.v 41) (.st USE_U) (SPARSE P))
def FINDIS (P : Prm) : PS :=
  .seq (.st (INITF P)) (.ite (.c 1) (.v 47) (.st SINGLE) (.seq (GAME P) (AFTERg P)))
def TF (P : Prm) (n : ℕ) : ℕ := TI P n + TSI n + TG P n + TU n + TS P n + 30
theorem PSHT_of_forall {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  intro m ⟨σ, hP, hA⟩
  exact h σ hP m ⟨σ, rfl, hA⟩
theorem inv16_big (P : Prm) (n : ℕ) (V : Finset (Fin n)) :
    Inv16 (fun σ => if Big P n V σ then (1 : ℝ) else 0) := by
  intro r r' h
  have h5 : 16 ≤ rg P n 5 := by have := rg0_ge P n; have := rg_mono P n (Nat.zero_le 5); omega
  have hiff : Big P n V r ↔ Big P n V r' := by
    unfold Big IsSet
    rw [h 26 (by norm_num)]
    constructor
    · rintro (h3 | ⟨S, hS, hc⟩)
      · exact Or.inl h3
      · exact Or.inr ⟨S, fun i => by rw [← h _ (by omega)]; exact hS i, hc⟩
    · rintro (h3 | ⟨S, hS, hc⟩)
      · exact Or.inl h3
      · exact Or.inr ⟨S, fun i => by rw [h _ (by omega)]; exact hS i, hc⟩
  simp only [hiff]
theorem X1_FX (P : Prm) (n NB : ℕ) (hNB : rg P n 21 ≤ NB) (a : ℕ) (h : X1 P n a) : FX P n NB a := by
  have := rg_mono P n (show 5 ≤ 10 by norm_num)
  have := rg_mono P n (show 13 ≤ 20 by norm_num)
  rcases h with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
theorem XS_FX (P : Prm) (n NB : ℕ) (a : ℕ) (h : XS P n a) : FX P n NB a := by
  have := rg_mono P n (show 6 ≤ 20 by norm_num)
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
theorem XS_lt (P : Prm) (n : ℕ) (a : ℕ) (h : XS P n a) : a < rg P n 21 := by
  have := rg_mono P n (show 6 ≤ 21 by norm_num)
  have := rg_ge98 P (n := n)
  rcases h with h | h | h
  · have := rg0_ge P n; have := rg_mono P n (Nat.zero_le 21); omega
  · have := rg0_ge P n; have := rg_mono P n (Nat.zero_le 21); omega
  · omega
theorem X1_lt (P : Prm) (n : ℕ) (a : ℕ) (h : X1 P n a) : a < rg P n 21 := by
  have := rg_mono P n (show 13 ≤ 21 by norm_num)
  rcases h with h | h
  · have := rg0_ge P n; have := rg_mono P n (Nat.zero_le 21); omega
  · omega
theorem mat_addr (P : Prm) (n : ℕ) (i j : Fin n) :
    rg P n 0 + i.val * n + j.val < rg P n 1 := by
  rw [rg_succ]
  have hSZ := n_le_SZ P n
  have h1 : i.val * n + j.val < n * n := by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * n + j.val < i.val * n + n := by omega
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ hi
  have h2 : n * n ≤ SZ P n := by unfold SZ; nlinarith [Nat.zero_le (tP P)]
  omega
theorem FX_mono (P : Prm) (n : ℕ) {NB NB' : ℕ} (h : NB ≤ NB') (j : ℕ) (hx : FX P n NB' j) :
    FX P n NB j := by
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (Or.inl hx))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (le_trans h hx)))))))
theorem findis_spec (P : Prm) (hP : Ok P) (W n STEP NB : ℕ) (A : Fin n → Fin n → Prop)
    (V : Finset (Fin n)) (σ0 : ℕ → ℤ) (h : FPre P W n STEP A V NB σ0) :
    PSHT W (FINDIS P) (· = σ0) (FPost P n STEP A V NB σ0)
      (fun σ => if Big P n V σ then 1 else 0) (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2))
      (KF P n) (TF P n) := by
  obtain ⟨l16, l17, l18, l21, l25, l29, l30⟩ := h.lay
  have hn1 : 1 ≤ n := by obtain ⟨v, _⟩ := h.ne; exact Fin.pos v
  have hw := h.wok
  have hNB0 := h.nb0
  have g0 := rg_ge98 P hn1 0
  have hSZ := n_le_SZ P n
  have hn4NB : n + 4 ≤ NBmax P n STEP := by
    have h1 := rg21_le P n STEP
    have h2 : rg P n 21 = rg P n 20 + SZ P n := rg_succ P n 20
    omega
  have hW1 : 98 < 2 ^ W := lt_of_WOK hw (by have := rg21_le P n STEP; have := rg_ge98 P hn1 21; omega)
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW1
  have hVn : V.card ≤ n := by
    calc V.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ V
      _ = n := Finset.card_fin n
  have hM2 := M0_ge_two P
  have hcc : (1 - (1 / 2 : ℝ) ^ (n + 2)) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
    linarith
  have hB := inv16_big P n V
  have hcst := Inv16.const (1 - (1 / 2 : ℝ) ^ (n + 2))
  have hI : PSHT W (.st (INITF P)) (· = σ0) (I1 P n V σ0) (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2))
      (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2)) 0 (TI P n) := by
    apply PSHT.st _ hcst hcst
    rintro σ' rfl
    exact (initf_ht P hw V σ' hn1 l21 l29 l30 h.vset).mono (fun _ h => h)
      (fun σ hσ => ⟨hσ, le_rfl⟩) le_rfl
  have g13 := rg_ge98 P hn1 13
  have g10 := rg_ge98 P hn1 10
  have tr1 : ∀ σ1, I1 P n V σ0 σ1 → ∀ a, (a < 40 ∨ (48 ≤ a ∧ a < rg P n 10) ∨ rg P n 13 ≤ a) →
      σ1 a = σ0 a := by
    intro σ1 hI1 a ha
    exact hI1.1 a (fun hx => by rcases hx with hx | hx <;> rcases ha with ha | ha | ha <;> omega)
  have hr := rg_facts P n
  obtain ⟨r3, r10, r11, r12, r13, r2⟩ := hr
  have hr1 := rg_succ P n 0
  have hr21 := rg_mono P n (show 13 ≤ 21 by norm_num)
  have g5 := rg_ge98 P hn1 5
  have hS : PSHT W (.st SINGLE)
      (fun σ => I1 P n V σ0 σ ∧ Ex.eval σ (.c 1) ≤ Ex.eval σ (.v 47)) (FPost P n STEP A V NB σ0)
      (fun σ => if Big P n V σ then 1 else 0) (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2))
      ((n + 1) * P.pd.eval n + KS P n) (TSI n) := by
    refine (PSHT.st (T := TSI n) ?_ hB hcst).mono (fun _ h => h) (fun _ h => h) hB hB hcst hcst
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
    rintro σ1 ⟨hI1, hc⟩
    have hcond : V.card < M0 P ∨ n ≤ 2 := by
      have h47 := hI1.2.2.2.2.2.2.2
      simp only [Ex.eval, h47] at hc
      unfold indZ at hc
      by_contra hh; rw [if_neg hh] at hc; norm_num at hc
    have s21 : σ1 21 = n := by rw [tr1 σ1 hI1 21 (Or.inl (by norm_num)), l21]
    have s29 : σ1 29 = SZ P n := by rw [tr1 σ1 hI1 29 (Or.inl (by norm_num)), l29]
    have s30 : σ1 30 = rg P n 0 := by rw [tr1 σ1 hI1 30 (Or.inl (by norm_num)), l30]
    have sv : IsSet σ1 (rg P n 2) n V := by
      rw [isSet_iff]; intro j hj
      rw [tr1 σ1 hI1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
      exact (isSet_iff σ0 _ n V).1 h.vset j hj
    refine (single_ht P hw V h.ne σ1 hn1 s21 s29 s30 sv).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hfr, h26, hset⟩
    have hBig : Big P n V σ := by
      refine Or.inr ⟨{V.min' h.ne}, hset, ?_⟩
      rw [Finset.card_singleton]
      exact big_single P hP hn1 (by rcases hcond with hc | hc <;> omega)
    refine ⟨⟨fun j hj hnf => ?_, ⟨NB, ?_, le_rfl, by omega, fun a ha => ?_⟩, Or.inl ⟨h26, _, hset,
      Finset.singleton_nonempty _, by simpa using Finset.min'_mem V h.ne, ?_⟩⟩, ?_⟩
    · rw [hfr j (fun hx => hnf (XS_FX P n NB j hx)), hI1.1 j (fun hx => hnf (X1_FX P n NB hNB0 j hx))]
    · rw [hfr 24 (fun hx => by rcases hx with hx | hx | hx <;> omega),
        hI1.1 24 (fun hx => by rcases hx with hx | hx <;> omega), h.nb]
    · rw [hfr a (fun hx => by have := XS_lt P n a hx; omega),
        hI1.1 a (fun hx => by have := X1_lt P n a hx; omega), h.fresh a ha]
    · intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      rw [hx, hy]; exact h.irr _
    · rw [if_pos hBig]; exact hcc
  have hr10 := rg_mono P n (show 1 ≤ 10 by norm_num)
  have fpre1 : ∀ σ1, I1 P n V σ0 σ1 → FPre P W n STEP A V NB σ1 := by
    intro σ1 hI1
    have sv : IsSet σ1 (rg P n 2) n V := by
      rw [isSet_iff]; intro j hj
      rw [tr1 σ1 hI1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
      exact (isSet_iff σ0 _ n V).1 h.vset j hj
    exact { lay := ⟨by rw [tr1 σ1 hI1 16 (Or.inl (by norm_num))]; exact l16,
                    by rw [tr1 σ1 hI1 17 (Or.inl (by norm_num))]; exact l17,
                    by rw [tr1 σ1 hI1 18 (Or.inl (by norm_num))]; exact l18,
                    by rw [tr1 σ1 hI1 21 (Or.inl (by norm_num))]; exact l21,
                    by rw [tr1 σ1 hI1 25 (Or.inl (by norm_num))]; exact l25,
                    by rw [tr1 σ1 hI1 29 (Or.inl (by norm_num))]; exact l29,
                    by rw [tr1 σ1 hI1 30 (Or.inl (by norm_num))]; exact l30⟩
            stepok := h.stepok, wok := hw, symm := h.symm, irr := h.irr
            mat := fun i j => by
              have := mat_addr P n i j
              rw [tr1 σ1 hI1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact h.mat i j
            vset := sv, ne := h.ne, col3 := h.col3
            nb := by rw [tr1 σ1 hI1 24 (Or.inl (by norm_num))]; exact h.nb
            nb0 := h.nb0, nbmax := h.nbmax
            fresh := fun a ha => by
              rw [tr1 σ1 hI1 a (Or.inr (Or.inr (by omega)))]; exact h.fresh a ha }
  have hG : PSHT W (GAME P)
      (fun σ => I1 P n V σ0 σ ∧ ¬ Ex.eval σ (.c 1) ≤ Ex.eval σ (.v 47))
      (fun σ => ∃ σ1, I1 P n V σ0 σ1 ∧ M0 P ≤ V.card ∧ 3 ≤ n ∧ GPost P n STEP A V NB σ1 σ)
      (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2)) (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2)) (KG P n) (TG P n) := by
    apply PSHT_of_forall
    rintro σ1 ⟨hI1, hc⟩
    have hcond : M0 P ≤ V.card ∧ 3 ≤ n := by
      have h47 := hI1.2.2.2.2.2.2.2
      simp only [Ex.eval, h47] at hc
      unfold indZ at hc
      by_cases hh : V.card < M0 P ∨ n ≤ 2
      · rw [if_pos hh] at hc; norm_num at hc
      · push_neg at hh; omega
    have hGP : GPre P W n STEP A V NB σ1 :=
      { fpre := fpre1 σ1 hI1, m := hI1.2.1, big := hcond.1, w := hI1.2.2.1, vs := hI1.2.2.2.1,
        u := hI1.2.2.2.2.1, r2 := hI1.2.2.2.2.2.1, gd := hI1.2.2.2.2.2.2.1 }
    exact (game_spec P hP W n STEP NB A V σ1 hGP _).mono (fun _ h => h)
      (fun σ hσ => ⟨σ1, hI1, hcond.1, hcond.2, hσ⟩) hcst hcst hcst hcst
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl le_rfl
  have hmul : (n + 1) * STEP ≤ (2 * n + 3) * STEP := Nat.mul_le_mul_right _ (by omega)
  have hmul2 : (n + 1) * STEP + (n + 2) * STEP = (2 * n + 3) * STEP := by ring
  have trG : ∀ σ1 σ, I1 P n V σ0 σ1 → GPost P n STEP A V NB σ1 σ →
      ∀ j, 16 ≤ j → ¬ FX P n NB j → σ j = σ0 j := fun σ1 σ hI1 hGP j hj hnf => by
    rw [hGP.frame j hj hnf, hI1.1 j (fun hx => hnf (X1_FX P n NB hNB0 j hx))]
  have FXlo : ∀ j, 16 ≤ j → j < 40 → j ≠ 20 → j ≠ 24 → j ≠ 26 → j ≠ 27 → j ≠ 28 →
      ¬ FX P n NB j := fun j h1 h2 h3 h4 h5 h6 h7 hx => by
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> omega
  have hA : PSHT W (AFTERg P)
      (fun σ => ∃ σ1, I1 P n V σ0 σ1 ∧ M0 P ≤ V.card ∧ 3 ≤ n ∧ GPost P n STEP A V NB σ1 σ)
      (FPost P n STEP A V NB σ0) (fun σ => if Big P n V σ then 1 else 0)
      (fun _ => 1 - (1 / 2 : ℝ) ^ (n + 2)) (KS P n)
      ((Ex.c 2).size + (Ex.v 42).size + (0 + ((Ex.div (.add (.v 40) (.c 3)) (.c 4)).size +
        (Ex.v 41).size + (TU n + TS P n + 2)) + 2)) := by
    apply PSHT.ite hcst (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => ⟨by simp only [Ex.ok]; rw [show Int.natAbs 2 = 2 from rfl]; omega, by simp [Ex.ok]⟩)
    · refine (PSHT.st (T := 0) ?_ hB hcst).mono (fun _ h => h) (fun _ h => h) hB hB hcst hcst
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
      rintro σ ⟨⟨σ1, hI1, hM, h3, hGP⟩, hc⟩
      refine (SHT.skip _).mono (fun _ h => h) ?_ le_rfl
      rintro σ' rfl
      rcases hGP.res with ⟨hg2, hFR, hBig⟩ | ⟨hg1, _⟩
      · obtain ⟨NB', h24, hle, hle2, hfr⟩ := hGP.nb
        exact ⟨⟨trG σ1 σ' hI1 hGP, ⟨NB', h24, hle, by omega, hfr⟩, hFR⟩, by rw [if_pos hBig]; exact hcc⟩
      · simp only [Ex.eval, hg1] at hc; norm_num at hc
    · apply PSHT.ite hcst (by simp [Ex.depth]) (by simp [Ex.depth])
      · rintro σ ⟨⟨σ1, hI1, hM, h3, hGP⟩, _⟩
        have hm := hGP.m
        refine ⟨⟨⟨by simp [Ex.ok], ⟨by simp only [Ex.ok]; rw [show Int.natAbs 3 = 3 from rfl]; omega,
          ?_⟩⟩, ⟨by simp only [Ex.ok]; rw [show Int.natAbs 4 = 4 from rfl]; omega, ?_⟩⟩, by simp [Ex.ok]⟩
        · simp only [Ex.eval, hm]
          rw [show (V.card : ℤ) + 3 = ((V.card + 3 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
          exact lt_of_WOK hw (by omega)
        · simp only [Ex.eval, hm]
          rw [show ((V.card : ℤ) + 3) / 4 = (((V.card + 3) / 4 : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
          exact lt_of_WOK hw (by omega)
      · 
        refine (PSHT.st (T := TU n) ?_ hB hcst).mono (fun _ h => h) (fun _ h => h) hB hB hcst hcst
          (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
        rintro σ2 ⟨⟨⟨σ1, hI1, hM, h3, hGP⟩, hc⟩, hc2⟩
        rcases hGP.res with ⟨hg2, _, _⟩ | ⟨hg1, Wf, Vs, U, R2, hW, hVs, hU, h41, hVsV, hUV, hUi, hR2,
          hR2U, hcov, hhalf, hdeg⟩
        · simp only [Ex.eval, hg2] at hc; norm_num at hc
        have hm := hGP.m
        have hle : V.card ≤ 4 * R2 := by
          simp only [Ex.eval, hm, h41] at hc2
          have : ((V.card : ℤ) + 3) / 4 ≤ (R2 : ℤ) := hc2
          omega
        have s21 : σ2 21 = n := by rw [trG σ1 σ2 hI1 hGP 21 (by norm_num) (FXlo 21 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)), l21]
        have s29 : σ2 29 = SZ P n := by rw [trG σ1 σ2 hI1 hGP 29 (by norm_num) (FXlo 29 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)), l29]
        have s30 : σ2 30 = rg P n 0 := by rw [trG σ1 σ2 hI1 hGP 30 (by norm_num) (FXlo 30 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)), l30]
        refine (useu_ht P hw U σ2 hn1 s21 s29 s30 hU).mono (fun _ h => h) ?_ le_rfl
        rintro σ ⟨hfr, h26, hset⟩
        have hR2pos : 0 < R2 := by omega
        have hBig : Big P n V σ := Or.inr ⟨U, hset, big_useU P hP hn1 hR2 hle⟩
        obtain ⟨NB', h24, hle1, hle2, hfrN⟩ := hGP.nb
        refine ⟨⟨fun j hj hnf => ?_, ⟨NB', ?_, hle1, by omega, fun a ha => ?_⟩, Or.inl ⟨h26, U, hset,
          hR2U hR2pos, hUV, hUi⟩⟩, by rw [if_pos hBig]; exact hcc⟩
        · rw [hfr j (fun hx => hnf (XS_FX P n NB j hx))]; exact trG σ1 σ2 hI1 hGP j hj hnf
        · rw [hfr 24 (fun hx => by rcases hx with hx | hx | hx <;> omega), h24]
        · rw [hfr a (fun hx => by have := XS_lt P n a hx; omega)]; exact hfrN a ha
      · 
        apply PSHT_of_forall
        rintro σ2 ⟨⟨⟨σ1, hI1, hM, h3, hGP⟩, hc⟩, hc2⟩
        rcases hGP.res with ⟨hg2, _, _⟩ | ⟨hg1, Wf, Vs, U, R2, hW, hVs, hU, h41, hVsV, hUV, hUi, hR2,
          hR2U, hcov, hhalf, hdeg⟩
        · simp only [Ex.eval, hg2] at hc; norm_num at hc
        have hm := hGP.m
        have hgt : ¬ V.card ≤ 4 * R2 := by
          intro hle
          apply hc2
          simp only [Ex.eval, hm, h41]
          omega
        obtain ⟨NB', h24, hle1, hle2, hfrN⟩ := hGP.nb
        have g0' : 234 ≤ rg P n 0 := by
          have h9 : 9 ≤ n * n := Nat.mul_le_mul h3 h3
          have := rg0_ge P n; omega
        have trR : ∀ j, 16 ≤ j → j < 40 → j ≠ 20 → j ≠ 24 → j ≠ 26 → j ≠ 27 → j ≠ 28 →
            σ2 j = σ0 j := fun j a b c d e f g => trG σ1 σ2 hI1 hGP j a (FXlo j a b c d e f g)
        have hSP : SPre P W n STEP A V Vs NB' σ2 :=
          { lay := ⟨by rw [trR 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)]; exact l16,
                    by rw [trR 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)]; exact l17,
                    by rw [trR 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)]; exact l18,
                    by rw [trR 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)]; exact l21,
                    by rw [trR 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)]; exact l25,
                    by rw [trR 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)]; exact l29,
                    by rw [trR 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)]; exact l30⟩
            stepok := h.stepok, wok := hw, symm := h.symm, irr := h.irr
            mat := fun i j => by
              have := mat_addr P n i j
              have h5 := rg_mono P n (show 1 ≤ 5 by norm_num)
              rw [trG σ1 σ2 hI1 hGP _ (by omega) (fun hx => by
                rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> omega)]
              exact h.mat i j
            col3 := h.col3, nb := h24, nb0 := le_trans h.nb0 hle1
            nbmax := by have := h.nbmax; omega
            fresh := hfrN, m := hm, big := hM, vs := hVs, sub := hVsV
            quarter := by omega
            degen := hdeg }
        refine (sparse_spec P hP W n STEP NB' A V Vs σ2 hSP).mono (fun _ h => h) ?_ hB hB hcst hcst
          (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl le_rfl
        rintro σ hSPost
        obtain ⟨NB'', h24', hle1', hle2', hfrN'⟩ := hSPost.nb
        refine ⟨fun j hj hnf => ?_, ⟨NB'', h24', le_trans hle1 hle1', by omega, hfrN'⟩, Or.inl hSPost.res⟩
        rw [hSPost.frame j hj (fun hx => hnf (FX_mono P n hle1 j hx))]
        exact trG σ1 σ2 hI1 hGP j hj hnf
  have hITE := PSHT.ite (a := .c 1) (b := .v 47) (s1 := .st SINGLE) (s2 := .seq (GAME P) (AFTERg P))
    hcst (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ _ => ⟨by simp only [Ex.ok]; rw [show Int.natAbs 1 = 1 from rfl]; omega, by simp [Ex.ok]⟩)
    hS (PSHT.seq hG hA)
  have hall := PSHT.seq hI hITE
  refine hall.mono (fun _ h => h) (fun _ h => h) hB hB hcst hcst (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    ?_ ?_
  · have h1 : (n + 1) * P.pd.eval n ≤ (n + 2) * P.pd.eval n := Nat.mul_le_mul_right _ (by omega)
    simp only [KF, KS, KG]; omega
  · simp only [TF, Ex.size]; omega
theorem TF_poly (P : Prm) : ∃ pT : Polynomial ℕ, ∀ n, TF P n ≤ pT.eval n := by
  obtain ⟨pG, hG⟩ := TG_poly P
  obtain ⟨pS, hS⟩ := TS_poly P
  have hfc : ∀ N S Tb : ℕ, forCost N S Tb = N * (Tb + S + 9) + (S + 7) := by
    intro N S Tb; unfold forCost; ring
  refine ⟨pG + pS + Polynomial.C (BODY1.cost + 10 + (BODYS.cost + 10) + (BODYU.cost + 10)) *
    Polynomial.X + Polynomial.C (2 + 8 + 4 + (CMP P).cost + 2 + 8 + 2 + 8 + 2 + 30), fun n => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have h1 := hG n
  have h2 := hS n
  simp only [TF, TI, TSI, TU, hfc]
  nlinarith
end RecGaussColoring.Main.B2R
open Classical
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap
noncomputable section
namespace RecGaussColoring.Main.B2R
namespace MM
def B0 (n : ℕ) : ℕ := inBase (n * n + 1) + (n * n + 1)
theorem rg_eq (P : Prm) (n k : ℕ) : rg P n k = B0 n + k * SZ P n := rfl
theorem B0_eq (n : ℕ) : B0 n = 17 * (n * n) + 81 := by
  simp only [B0, inBase]; ring
theorem tP_ge (P : Prm) : 8 ≤ tP P := by
  unfold tP
  have : 1 ≤ 4 ^ P.q := Nat.one_le_pow _ _ (by norm_num)
  omega
theorem SZ_ge (P : Prm) (n : ℕ) : n * n + n + 4 ≤ SZ P n := by
  unfold SZ
  have := tP_ge P
  nlinarith
theorem SZ_eq (P : Prm) (n : ℕ) : SZ P n = (tP P + 1) * (n * n + n + 4) := rfl
def Cq (P : Prm) : ℕ := P.qq.eval 1 + 1
def dq (P : Prm) : ℕ := P.qq.natDegree
def K0 (P : Prm) : ℕ := CPof P.Ps + CPof P.Pd + 16
def M1 (P : Prm) (n : ℕ) : ℕ := 3 * ((tP P * n) * (tP P * n)) + 4
def Eof (P : Prm) (n : ℕ) : ℕ := Cq P * M1 P n ^ dq P
def STEPof (P : Prm) (n : ℕ) : ℕ := 2 ^ Eof P n + (K0 P + M1 P n)
theorem qq_le (P : Prm) (m : ℕ) : P.qq.eval m ≤ Cq P * (m + 1) ^ dq P := by
  have h1 : P.qq.eval m ≤ P.qq.eval 1 * (m + 1) ^ dq P := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simp only [one_pow, mul_one]
    apply Nat.mul_le_mul_left
    calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + 1) ^ dq P := Nat.pow_le_pow_right (by omega) (by
          simp only [Finset.mem_range] at hi; unfold dq; omega)
  have h2 : P.qq.eval 1 * (m + 1) ^ dq P ≤ Cq P * (m + 1) ^ dq P :=
    Nat.mul_le_mul_right _ (by unfold Cq; omega)
  omega
theorem stepok (P : Prm) (n : ℕ) : STEPOK P n (STEPof P n) := by
  unfold STEPOK STEPof
  have h1 : P.qq.eval (3 * (tP P * n) ^ 2 + 3) ≤ Eof P n := by
    have := qq_le P (3 * (tP P * n) ^ 2 + 3)
    unfold Eof M1
    have e : 3 * (tP P * n) ^ 2 + 3 + 1 = 3 * ((tP P * n) * (tP P * n)) + 4 := by ring
    rw [e] at this; exact this
  have h2 : 2 ^ P.qq.eval (3 * (tP P * n) ^ 2 + 3) ≤ 2 ^ Eof P n :=
    Nat.pow_le_pow_right (by norm_num) h1
  unfold K0 M1
  nlinarith [sq_nonneg (tP P * n)]
theorem M1_ge (P : Prm) (n : ℕ) : 1 ≤ M1 P n := by unfold M1; omega
theorem Eof_ge (P : Prm) (n : ℕ) (i : ℕ) (hi : i ≤ dq P) : M1 P n ^ i ≤ Eof P n := by
  unfold Eof
  have : M1 P n ^ i ≤ M1 P n ^ dq P := Nat.pow_le_pow_right (M1_ge P n) hi
  have : 1 ≤ Cq P := by unfold Cq; omega
  calc M1 P n ^ i ≤ M1 P n ^ dq P := by assumption
    _ = 1 * M1 P n ^ dq P := (one_mul _).symm
    _ ≤ Cq P * M1 P n ^ dq P := Nat.mul_le_mul_right _ this
theorem Eof_le_STEP (P : Prm) (n : ℕ) : Eof P n < STEPof P n := by
  unfold STEPof
  have := Nat.lt_two_pow_self (n := Eof P n)
  omega
def rgE (k : ℕ) : Ex := .add (.v 30) (.mul (.c k) (.v 29))
def atE (k : ℕ) (e : Ex) : Ex := .add (rgE k) e
def powE (e : Ex) : ℕ → Ex
  | 0 => .c 1
  | k + 1 => .mul (powE e k) e
def tPn (P : Prm) : Ex := .mul (.c (tP P)) (.v 21)
def rowE (r : ℕ) : Ex := .rd (.add (.v 30) (.add (.mul (.v r) (.v 21)) (.v 32)))
def orE (a b : Ex) : Ex := .sub (.add a b) (.mul a b)
def SETA (P : Prm) : St := St.seqs [
  .asg 21 (.rd (.v 17)),
  .asg 29 (.mul (.c (tP P + 1)) (.add (.add (.mul (.v 21) (.v 21)) (.v 21)) (.c 4))),
  .asg 30 (.v 18),
  .asg 33 (.add (.mul (.c 3) (.mul (tPn P) (tPn P))) (.c 4)),
  .asg 34 (.mul (.c (Cq P)) (powE (.v 33) (dq P))),
  .asg 36 (.c 1)]
def SLOOP : St := St.forL 35 (.v 34) (.asg 36 (.mul (.c 2) (.v 36)))
def SETB (P : Prm) : St := St.seqs [
  .asg 25 (.add (.v 36) (.add (.c (K0 P)) (.v 33))),
  .asg 24 (rgE 21)]
def SETUP (P : Prm) : St := .seq (SETA P) (.seq SLOOP (SETB P))
def INIT1 : St :=
  St.forL 32 (.mul (.v 21) (.v 21)) (.wr (.add (.v 30) (.v 32)) (.rd (.add (.add (.v 17) (.c 1)) (.v 32))))
def INIT2 : St :=
  St.forL 32 (.v 21) (St.seqs [.wr (atE 1 (.v 32)) (.c 1), .wr (atE 2 (.v 32)) (.c 1),
    .wr (atE 3 (.v 32)) (.v 32)])
def INITB : St := .seq (.asg 22 (.c 0)) (.asg 23 (.v 21))
def INIT : St := .seq INIT1 (.seq INIT2 INITB)
def TRIV1 : St := St.forL 32 (.v 21) (.seq (.wr (atE 2 (.v 32)) (.c 0)) (.wr (atE 4 (.v 32)) (.v 32)))
def TRIVB : St := .seq (.asg 22 (.v 21)) (.asg 23 (.c 0))
def TRIV : St := .seq TRIV1 TRIVB
def CBODY : St := St.ifLe (.c 1) (.rd (atE 5 (.v 32)))
  (St.seqs [.wr (atE 4 (.v 32)) (.v 22), .wr (atE 2 (.v 32)) (.c 0), .asg 23 (.sub (.v 23) (.c 1))])
def CLOOP : St := St.forL 32 (.v 21) CBODY
def COLOUR : St := .seq CLOOP (.asg 22 (.add (.v 22) (.c 1)))
def MG1 : St := St.forL 32 (.v 21) (.wr (atE 13 (.v 32)) (orE (rowE 27) (rowE 28)))
def MG2 : St := St.forL 32 (.v 21)
  (.seq (.wr (.add (.v 30) (.add (.mul (.v 27) (.v 21)) (.v 32))) (.rd (atE 13 (.v 32))))
        (.wr (.add (.v 30) (.add (.mul (.v 32) (.v 21)) (.v 27))) (.rd (atE 13 (.v 32)))))
def MG3 : St := St.seqs [.wr (atE 1 (.v 28)) (.c 0), .wr (atE 2 (.v 28)) (.c 0),
  .asg 23 (.sub (.v 23) (.c 1))]
def MG4 : St := St.forL 32 (.v 21)
  (St.ifEq (.rd (atE 3 (.v 32))) (.v 28) (.wr (atE 3 (.v 32)) (.v 27)) .skip)
def MERGE : St := .seq MG1 (.seq MG2 (.seq MG3 MG4))
def PROC : St := .ite (.v 26) (.c 1) COLOUR MERGE
def BODY (P : Prm) : PS := .ite (.c 1) (.v 23) (.seq (FINDIS P) (.st PROC)) (.st .skip)
def LOOP (P : Prm) : PS := PS.forL 31 (.v 21) (BODY P)
def OUT1 : St :=
  St.forL 32 (.v 21) (.wr (.add (atE 20 (.v 32)) (.c 1)) (.rd (.add (rgE 4) (.rd (atE 3 (.v 32))))))
def OUTB : St := .seq (.wr (rgE 20) (.v 21)) (.asg 19 (rgE 20))
def OUT : St := .seq OUT1 OUTB
def SI (P : Prm) : St := .seq (SETUP P) INIT
def SP (P : Prm) : PS := .seq (.st (SI P)) (.seq (.ite (.v 21) (.c 2) (.st TRIV) (LOOP P)) (.st OUT))
theorem upd_apply (σ : ℕ → ℤ) (a b : ℕ) (z : ℤ) :
    Function.update σ a z b = if b = a then z else σ b := by
  simp [Function.update_apply]
theorem toNat_nat (m : ℕ) : ((m : ℤ)).toNat = m := Int.toNat_natCast m
def NBm (P : Prm) (n : ℕ) : ℕ := NBmax P n (STEPof P n)
theorem wok_big {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) :
    2 ^ 64 * (NBmax P n STEP + 1) < 2 ^ W := by
  unfold WOK at h
  have : 1 ≤ (4 * (tP P + 1) * (n + 1)) ^ (P.p + P.q + 4) := Nat.one_le_pow _ _ (by positivity)
  nlinarith
theorem small {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) {z : ℤ} (h0 : 0 ≤ z)
    (h1 : z ≤ 2 ^ 64 * (NBmax P n STEP : ℤ)) : z.natAbs < 2 ^ W := by
  have := wok_big h
  have h2 : z.natAbs ≤ 2 ^ 64 * NBmax P n STEP := by omega
  omega
theorem small' {P : Prm} {n STEP W : ℕ} (h : WOK P n STEP W) {z : ℤ}
    (h1 : z.natAbs ≤ 2 ^ 64 * NBmax P n STEP) : z.natAbs < 2 ^ W := by
  have := wok_big h
  omega
theorem NBmax_ge (P : Prm) (n STEP : ℕ) : rg P n 21 + STEP ≤ NBmax P n STEP := by
  unfold NBmax
  have : STEP ≤ (n * (2 * n + 3) + 1) * STEP := Nat.le_mul_of_pos_left _ (by omega)
  omega
theorem rg21_ge (P : Prm) (n : ℕ) : B0 n + 21 * (n * n + n + 4) ≤ rg P n 21 := by
  rw [rg_eq]; have := SZ_ge P n; omega
theorem getD_flatMap_blocks {α β : Type*} (g : α → List β) (m : ℕ) (hg : ∀ a, (g a).length = m)
    (d : β) : ∀ (l : List α) (i : ℕ) (hi : i < l.length) (j : ℕ), j < m →
      (l.flatMap g).getD (i * m + j) d = (g l[i]).getD j d
  | [], i, hi, _, _ => by simp at hi
  | a :: l, 0, _, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [hg]; exact hj)]
  | a :: l, i + 1, hi, j, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [hg]; nlinarith)]
    rw [hg, show (i + 1) * m + j - m = i * m + j by rw [Nat.add_mul]; omega]
    exact getD_flatMap_blocks g m hg d l i (by simp at hi; omega) j hj
theorem encGraph_length (I : Graph3) : (encGraph I).length = I.n * I.n + 1 := by
  simp [encGraph, List.length_flatMap]
theorem encGraph_get0 (I : Graph3) : (encGraph I).getD 0 0 = I.n := by
  simp [encGraph]
theorem encGraph_get (I : Graph3) (i j : Fin I.n) :
    (encGraph I).getD (1 + (i.val * I.n + j.val)) 0 = if I.G.Adj i j then 1 else 0 := by
  unfold encGraph
  rw [show 1 + (i.val * I.n + j.val) = (i.val * I.n + j.val) + 1 by omega]
  simp only [List.getD_cons_succ]
  rw [getD_flatMap_blocks _ I.n (by simp) 0 (List.finRange I.n) i.val (by simp) j.val j.isLt]
  simp only [List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
theorem powE_eval (e : Ex) (σ : ℕ → ℤ) : ∀ k, (powE e k).eval σ = (e.eval σ) ^ k
  | 0 => by simp [powE, Ex.eval]
  | k + 1 => by simp [powE, Ex.eval, powE_eval e σ k, pow_succ]
theorem powE_depth (i : ℕ) : ∀ k, (powE (.v i) k).depth ≤ 2
  | 0 => by simp [powE, Ex.depth]
  | k + 1 => by
    have := powE_depth i k
    simp only [powE, Ex.depth]; omega
theorem powE_ok (W : ℕ) (e : Ex) (σ : ℕ → ℤ) (he : e.ok W σ) (h1 : 1 < 2 ^ W) : ∀ k,
    (∀ i, i ≤ k → ((e.eval σ) ^ i).natAbs < 2 ^ W) → (powE e k).ok W σ
  | 0, _ => by simpa [powE, Ex.ok] using h1
  | k + 1, h => by
    refine ⟨powE_ok W e σ he h1 k (fun i hi => h i (by omega)), he, ?_⟩
    rw [powE_eval, ← pow_succ]; exact h (k + 1) le_rfl
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
theorem preS_upd {x : List ℤ} {σ : ℕ → ℤ} (h : PreS x σ) {a : ℕ} (z : ℤ) (ha : a < 64)
    (h16 : a ≠ 16) (h17 : a ≠ 17) (h18 : a ≠ 18) : PreS x (Function.update σ a z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hb : ∀ j, a ≠ inBase x.length + j := fun j => by unfold inBase; omega
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun b hb' => ?_⟩
  · rw [Function.update_of_ne (Ne.symm h16)]; exact h1
  · rw [Function.update_of_ne (Ne.symm h17)]; exact h2
  · rw [Function.update_of_ne (Ne.symm h18)]; exact h3
  · rw [Function.update_of_ne (Ne.symm (hb j))]; exact h4 j hj
  · rw [Function.update_of_ne (by unfold inBase at hb'; omega)]; exact h5 b hb'
def SAP (P : Prm) (I : Graph3) (σ : ℕ → ℤ) : Prop :=
  PreS (encGraph I) σ ∧ σ 21 = I.n ∧ σ 29 = SZ P I.n ∧ σ 30 = rg P I.n 0 ∧ σ 33 = M1 P I.n ∧
    σ 34 = Eof P I.n ∧ σ 36 = 1
theorem nat_small {P : Prm} {n STEP W : ℕ} (hw : WOK P n STEP W) {m : ℕ}
    (hm : m ≤ 2 * NBmax P n STEP + 64) : m < 2 ^ W := by
  have := wok_big hw
  have h2 : 2 * NBmax P n STEP + 64 < 2 ^ 64 * (NBmax P n STEP + 1) := by
    have : (64 : ℕ) < 2 ^ 64 := by norm_num
    nlinarith
  omega
theorem int_small {P : Prm} {n STEP W : ℕ} (hw : WOK P n STEP W) {z : ℤ} (m : ℕ) (hz : z = m)
    (hm : m ≤ 2 * NBmax P n STEP + 64) : z.natAbs < 2 ^ W := by
  subst hz; rw [Int.natAbs_natCast]; exact nat_small hw hm
theorem SZ_le_NB (P : Prm) (n STEP : ℕ) : SZ P n ≤ NBmax P n STEP := by
  have := NBmax_ge P n STEP; rw [rg_eq] at this; nlinarith
theorem STEP_le_NB (P : Prm) (n STEP : ℕ) : STEP ≤ NBmax P n STEP := by
  have := NBmax_ge P n STEP; omega
theorem seta_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    SHT W (SETA P) (PreS (encGraph I)) (SAP P I) (SETA P).cost := by
  apply SHT.of_wp (by
    simp [SETA, St.seqs, St.dok, Ex.depth, tPn]; have := powE_depth 33 (dq P); omega) _ le_rfl
  intro σ hσ
  have hσ' := hσ
  obtain ⟨h16, h17, h18, hin, hz⟩ := hσ'
  rw [encGraph_length] at h16 h17 h18 hin hz
  have hn : σ (inBase (I.n * I.n + 1)) = I.n := by
    have := hin 0 (by omega); rw [add_zero] at this; rw [this, encGraph_get0]
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hTN := STEP_le_NB P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have hSe := SZ_eq P I.n
  have hE := Eof_le_STEP P I.n
  have hEg := fun i hi => Eof_ge P I.n i hi
  have hT := tP_ge P
  have hM1 : M1 P I.n = 3 * (tP P * I.n * (tP P * I.n)) + 4 := rfl
  have hEe : Eof P I.n = Cq P * M1 P I.n ^ dq P := rfl
  have hCq : Cq P ≤ Eof P I.n := by
    rw [hEe]; have := Nat.one_le_pow (dq P) (M1 P I.n) (M1_ge P I.n); nlinarith
  have hMS : M1 P I.n ≤ STEPof P I.n := by
    unfold STEPof; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have hA : tP P * I.n ≤ tP P * I.n * (tP P * I.n) := Nat.le_mul_self _
  have hB : I.n ≤ I.n * I.n := Nat.le_mul_self _
  have hTS : tP P + 1 ≤ SZ P I.n := by rw [hSe]; nlinarith
  have hw' := wok_big hw
  have hW : ∀ m : ℕ, m ≤ 2 ^ 64 → m < 2 ^ W := fun m hm =>
    lt_of_le_of_lt (le_trans hm (Nat.le_mul_of_pos_right _ (by omega))) hw'
  have hpw : ∀ τ : ℕ → ℤ, τ 33 = M1 P I.n → (powE (.v 33) (dq P)).ok W τ := fun τ hτ =>
    powE_ok W _ τ (by simp [Ex.ok]) (hW 1 (by norm_num)) _ (fun i hi => by
      simp only [Ex.eval, hτ]; rw [← Nat.cast_pow, Int.natAbs_natCast]
      have := hEg i hi; exact nat_small hw (by omega))
  simp only [SETA, St.seqs, wp, Ex.ok, Ex.eval, h17, toNat_nat, hn, Function.update_apply, tPn,
    powE_eval]
  norm_num
  refine ⟨by unfold inBase; omega, ⟨⟨?_, ⟨⟨?_, ?_⟩, hW 4 (by norm_num), ?_⟩, ?_⟩, ⟨⟨hW 3 (by norm_num), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hW 4 (by norm_num), ?_⟩,
    ⟨?_, hpw _ (by simp; push_cast [hM1]; ring), ?_⟩, by rintro rfl; simp at hw', ?_⟩⟩
  · exact int_small hw (tP P + 1) (by push_cast; ring) (by omega)
  · exact int_small hw (I.n * I.n) (by push_cast; ring) (by omega)
  · exact int_small hw (I.n * I.n + I.n) (by push_cast; ring) (by omega)
  · exact int_small hw (I.n * I.n + I.n + 4) (by push_cast; ring) (by omega)
  · exact int_small hw (SZ P I.n) (by rw [hSe]; push_cast; ring) (by omega)
  · exact nat_small hw (by omega)
  · exact int_small hw (tP P * I.n) (by push_cast; ring) (by omega)
  · exact int_small hw (tP P * I.n * (tP P * I.n)) (by push_cast; ring) (by omega)
  · exact int_small hw (3 * (tP P * I.n * (tP P * I.n))) (by push_cast; ring) (by omega)
  · exact int_small hw (M1 P I.n) (by rw [hM1]; push_cast; ring) (by omega)
  · exact nat_small hw (by omega)
  · exact int_small hw (Eof P I.n) (by rw [hEe, hM1]; push_cast; ring) (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat' (apply preS_upd _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact hσ
    · simp
    · simp [hSe]
    · simp [h18, rg_eq, B0]
    · simp [hM1]
    · simp [hEe, hM1]
    · simp
def SBP (P : Prm) (I : Graph3) (σ : ℕ → ℤ) : Prop :=
  PreS (encGraph I) σ ∧ σ 21 = I.n ∧ σ 29 = SZ P I.n ∧ σ 30 = rg P I.n 0 ∧ σ 33 = M1 P I.n ∧
    σ 34 = Eof P I.n ∧ σ 36 = 2 ^ Eof P I.n
theorem sloop_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    SHT W SLOOP (SAP P I) (SBP P I) (forCost (Eof P I.n) 1 (St.cost (.asg 36 (.mul (.c 2) (.v 36))))) := by
  have hTN := STEP_le_NB P I.n (STEPof P I.n)
  have hE := Eof_le_STEP P I.n
  have h2E : 2 ^ Eof P I.n ≤ STEPof P I.n := by unfold STEPof; exact Nat.le_add_right _ _
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => PreS (encGraph I) σ ∧ σ 21 = I.n ∧ σ 29 = SZ P I.n ∧
    σ 30 = rg P I.n 0 ∧ σ 33 = M1 P I.n ∧ σ 34 = Eof P I.n ∧ σ 36 = 2 ^ j
  have h := SHT.forL (W := W) (i := 35) (hi := .v 34) (body := .asg 36 (.mul (.c 2) (.v 36)))
    (P := SAP P I) (Eof P I.n) Inv (by norm_num) (by simp [Ex.depth])
    (nat_small hw (by omega))
    (fun σ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨preS_upd h1 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6], by simp [h7]⟩)
    (fun j σ _ ⟨_, _, _, _, _, h6, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval, h6]⟩)
    (fun j σ z ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨preS_upd h1 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6], by simp [h7]⟩)
    (fun j hj => by
      apply SHT.of_wp rfl _ le_rfl
      rintro σ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩
      have hj2 : 2 * 2 ^ j ≤ 2 ^ Eof P I.n := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hj
      simp only [wp, Ex.ok, Ex.eval, h7]
      refine ⟨by norm_num, ⟨nat_small hw (by omega), by simp, int_small hw (2 * 2 ^ j) (by push_cast; ring) (by omega)⟩,
        ⟨preS_upd h1 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by simp [h2], by simp [h3],
          by simp [h4], by simp [h5], by simp [h6], by simp; ring⟩, by simp [h8]⟩)
  refine h.mono (fun σ h => h) (fun σ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩) le_rfl
def SUP (P : Prm) (I : Graph3) (σ : ℕ → ℤ) : Prop :=
  PreS (encGraph I) σ ∧ Lay P I.n (STEPof P I.n) σ ∧ σ 24 = rg P I.n 21
theorem setb_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    SHT W (SETB P) (SBP P I) (SUP P I) (SETB P).cost := by
  apply SHT.of_wp rfl _ le_rfl
  rintro σ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hTN := STEP_le_NB P I.n (STEPof P I.n)
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hK : K0 P + M1 P I.n ≤ STEPof P I.n := by unfold STEPof; exact Nat.le_add_left _ _
  have hK' : K0 P ≤ STEPof P I.n := by omega
  have hrg : rg P I.n 21 = rg P I.n 0 + 21 * SZ P I.n := by simp [rg_eq]
  obtain ⟨p16, p17, p18, p19, p20⟩ := h1
  rw [encGraph_length] at p16 p17 p18
  simp only [SETB, St.seqs, wp, Ex.ok, Ex.eval, rgE, Function.update_apply, h3, h4, h5, h7]
  norm_num
  refine ⟨⟨⟨nat_small hw (by omega), int_small hw (K0 P + M1 P I.n) (by push_cast; ring) (by omega)⟩,
      int_small hw (STEPof P I.n) (by unfold STEPof; push_cast; ring) (by omega)⟩,
    ⟨⟨nat_small hw (by omega), int_small hw (21 * SZ P I.n) (by push_cast; ring) (by omega)⟩,
      int_small hw (rg P I.n 21) (by rw [hrg]; push_cast; ring) (by omega)⟩, ?_⟩
  refine ⟨preS_upd (preS_upd ⟨?_, ?_, ?_, ?_, ?_⟩ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [encGraph_length]; simpa using p16
  · rw [encGraph_length]; simpa using p17
  · rw [encGraph_length]; simpa using p18
  · exact p19
  · exact p20
  · simp [p16]
  · simp [p17]
  · simp [p18]
  · simp [h2]
  · simp; unfold STEPof; push_cast; ring
  · simp [h3]
  · simp [h4]
  · simp [hrg]
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
theorem lay_upd {P : Prm} {n STEP : ℕ} {σ : ℕ → ℤ} (h : Lay P n STEP σ) {a : ℕ} (z : ℤ)
    (ha : a ≠ 16 ∧ a ≠ 17 ∧ a ≠ 18 ∧ a ≠ 21 ∧ a ≠ 25 ∧ a ≠ 29 ∧ a ≠ 30) :
    Lay P n STEP (Function.update σ a z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  exact ⟨by rw [Function.update_of_ne (Ne.symm a1)]; exact h1,
    by rw [Function.update_of_ne (Ne.symm a2)]; exact h2,
    by rw [Function.update_of_ne (Ne.symm a3)]; exact h3,
    by rw [Function.update_of_ne (Ne.symm a4)]; exact h4,
    by rw [Function.update_of_ne (Ne.symm a5)]; exact h5,
    by rw [Function.update_of_ne (Ne.symm a6)]; exact h6,
    by rw [Function.update_of_ne (Ne.symm a7)]; exact h7⟩
theorem lay_upd31 {P : Prm} {n STEP : ℕ} {σ : ℕ → ℤ} (h : Lay P n STEP σ) {a : ℕ} (z : ℤ)
    (ha : 31 ≤ a) : Lay P n STEP (Function.update σ a z) :=
  lay_upd h z (by omega)
theorem W_ne {P : Prm} {n STEP W : ℕ} (hw : WOK P n STEP W) : W ≠ 0 := by
  rintro rfl; have := wok_big hw; simp at this
theorem wp_wr_eq {W : ℕ} {a v : Ex} {Q : (ℕ → ℤ) → Prop} {σ : ℕ → ℤ} (addr : ℕ) (hok : a.ok W σ)
    (he : a.eval σ = (addr : ℤ)) (h16 : 16 ≤ addr) (hv : v.ok W σ)
    (hQ : Q (Function.update σ addr (v.eval σ))) : wp W (.wr a v) Q σ := by
  simp only [wp]
  exact ⟨hok, hv, by rw [he]; exact_mod_cast h16, by rw [he, toNat_nat]; exact hQ⟩
theorem wp_asg_eq {W : ℕ} {i : ℕ} {e : Ex} {Q : (ℕ → ℤ) → Prop} {σ : ℕ → ℤ} (h16 : 16 ≤ i)
    (hok : e.ok W σ) (hQ : Q (Function.update σ i (e.eval σ))) : wp W (.asg i e) Q σ :=
  ⟨h16, hok, hQ⟩
theorem lay_vals {P : Prm} {n STEP : ℕ} {σ : ℕ → ℤ} (h : Lay P n STEP σ) :
    σ 21 = n ∧ σ 25 = STEP ∧ σ 29 = SZ P n ∧ σ 30 = rg P n 0 ∧ σ 17 = inBase (n * n + 1) :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.2.1⟩
theorem atE_spec {P : Prm} {n W : ℕ} {σ : ℕ → ℤ} (hL : Lay P n (STEPof P n) σ)
    (hw : WOK P n (STEPof P n) W) (k r t : ℕ) (hr : 16 ≤ r) (hk : k ≤ 21) (ht : t ≤ SZ P n)
    (hσr : σ r = t) :
    (atE k (.v r)).ok W σ ∧ (atE k (.v r)).eval σ = ((rg P n k + t : ℕ) : ℤ) := by
  obtain ⟨h21, _, h29, h30, _⟩ := lay_vals hL
  have hSN := SZ_le_NB P n (STEPof P n)
  have hNB := NBmax_ge P n (STEPof P n)
  have hk' : rg P n k + SZ P n ≤ rg P n 21 + SZ P n := by
    simp only [rg_eq]; have := Nat.mul_le_mul_right (SZ P n) hk; omega
  have hr0 : rg P n k = rg P n 0 + k * SZ P n := by simp [rg_eq]
  have hkS : k * SZ P n ≤ rg P n 21 := by simp only [rg_eq]; have := Nat.mul_le_mul_right (SZ P n) hk; omega
  simp only [atE, rgE, Ex.ok, Ex.eval, h29, h30, hσr]
  refine ⟨⟨⟨by norm_num, ⟨nat_small hw (by omega), by norm_num, int_small hw (k * SZ P n) (by push_cast; ring) (by omega)⟩,
    int_small hw (rg P n k) (by rw [hr0]; push_cast; ring) (by omega)⟩, hr,
    int_small hw (rg P n k + t) (by rw [hr0]; push_cast; ring) (by omega)⟩, by rw [hr0]; push_cast; ring⟩
def I1 (P : Prm) (I : Graph3) (t : ℕ) (σ : ℕ → ℤ) : Prop :=
  Lay P I.n (STEPof P I.n) σ ∧ σ 24 = rg P I.n 21 ∧
    (∀ j, j < I.n * I.n + 1 → σ (inBase (I.n * I.n + 1) + j) = (encGraph I).getD j 0) ∧
    (∀ s, s < t → σ (rg P I.n 0 + s) = (encGraph I).getD (1 + s) 0) ∧
    ∀ a, rg P I.n 0 + t ≤ a → σ a = 0
theorem rg0_eq (P : Prm) (n : ℕ) : rg P n 0 = inBase (n * n + 1) + (n * n + 1) := by
  simp [rg_eq, B0]
theorem init1_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    SHT W INIT1 (SUP P I) (fun σ => I1 P I (I.n * I.n) σ ∧ σ 32 = I.n * I.n)
      (forCost (I.n * I.n) (Ex.size (.mul (.v 21) (.v 21)))
        (St.cost (.wr (.add (.v 30) (.v 32)) (.rd (.add (.add (.v 17) (.c 1)) (.v 32)))))) := by
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have hrg1 : rg P I.n 0 + SZ P I.n ≤ rg P I.n 21 := by simp only [rg_eq]; omega
  have hr0 := rg0_eq P I.n
  have hib : 64 ≤ inBase (I.n * I.n + 1) := by unfold inBase; omega
  apply SHT.forL (I.n * I.n) (I1 P I) (by norm_num) (by simp [Ex.depth])
    (nat_small hw (by omega))
  · rintro σ ⟨⟨p16, p17, p18, p19, p20⟩, hL, h24⟩
    rw [encGraph_length] at p19 p20
    refine ⟨lay_upd31 hL _ (by norm_num), by simp [h24], fun j hj => ?_, fun s hs => by omega,
      fun a ha => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact p19 j hj
    · rw [Function.update_of_ne (by omega)]; exact p20 a (by omega)
  · rintro j σ _ ⟨hL, _⟩
    obtain ⟨h21, _⟩ := lay_vals hL
    simp only [Ex.ok, Ex.eval, h21]
    exact ⟨⟨by norm_num, by norm_num, int_small hw (I.n * I.n) (by push_cast; ring) (by omega)⟩,
      by push_cast; ring⟩
  · rintro j σ z ⟨hL, h24, h3, h4, h5⟩
    refine ⟨lay_upd31 hL _ (by norm_num), by simp [h24], fun j hj => ?_, fun s hs => ?_,
      fun a ha => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h3 j hj
    · rw [Function.update_of_ne (by omega)]; exact h4 s hs
    · rw [Function.update_of_ne (by omega)]; exact h5 a ha
  · intro t ht
    apply SHT.of_wp rfl _ le_rfl
    rintro σ ⟨⟨hL, h24, h3, h4, h5⟩, h32⟩
    obtain ⟨h21, _, h29, h30, h17⟩ := lay_vals hL
    have hx := h3 (1 + t) (by omega)
    refine wp_wr_eq (rg P I.n 0 + t) ?_ ?_ (by omega) ?_ ?_
    · simp only [Ex.ok, Ex.eval, h30, h32]
      exact ⟨by norm_num, by norm_num, int_small hw (rg P I.n 0 + t) (by push_cast; ring) (by omega)⟩
    · simp only [Ex.eval, h30, h32]; push_cast; ring
    · simp only [Ex.ok, Ex.eval, h17, h32]
      refine ⟨⟨⟨by norm_num, by norm_num; exact W_ne hw, int_small hw (inBase (I.n * I.n + 1) + 1) (by push_cast; ring) (by omega)⟩,
        by norm_num, int_small hw (inBase (I.n * I.n + 1) + (1 + t)) (by push_cast; ring) (by omega)⟩, by omega⟩
    · have hv : Ex.eval σ (.rd (.add (.add (.v 17) (.c 1)) (.v 32))) = (encGraph I).getD (1 + t) 0 := by
        simp only [Ex.eval, h17, h32]
        rw [show ((inBase (I.n * I.n + 1) : ℕ) : ℤ) + 1 + (t : ℤ) = ((inBase (I.n * I.n + 1) + (1 + t) : ℕ) : ℤ) by
          push_cast; ring, toNat_nat, hx]
      rw [hv]
      refine ⟨⟨lay_upd31 hL _ (by omega), by rw [Function.update_of_ne (by omega)]; exact h24,
        fun j hj => ?_, fun s hs => ?_, fun a ha => ?_⟩, by rw [Function.update_of_ne (by omega)]; exact h32⟩
      · rw [Function.update_of_ne (by omega)]; exact h3 j hj
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
        · rw [Function.update_of_ne (by omega)]; exact h4 s hs
        · subst hs; simp
      · rw [Function.update_of_ne (by omega)]; exact h5 a (by omega)
structure GS (n : ℕ) where
  A : Fin n → Fin n → Prop
  V : Finset (Fin n)
  Al : Finset (Fin n)
  rep : Fin n → Fin n
structure MInv (P : Prm) (I : Graph3) (W : ℕ) (σ : ℕ → ℤ) (g : GS I.n) (NB : ℕ) : Prop where
  lay : Lay P I.n (STEPof P I.n) σ
  wok : WOK P I.n (STEPof P I.n) W
  mat : IsMat σ (rg P I.n 0) I.n g.A
  symm : ∀ i j, g.A i j → g.A j i
  irr : ∀ i, ¬ g.A i i
  al : IsSet σ (rg P I.n 1) I.n g.Al
  vset : IsSet σ (rg P I.n 2) I.n g.V
  vsub : g.V ⊆ g.Al
  rep : ∀ w : Fin I.n, σ (rg P I.n 3 + w.val) = ((g.rep w : ℕ) : ℤ)
  repal : ∀ w, g.rep w ∈ g.Al
  adj : ∀ x y : Fin I.n, I.G.Adj x y → g.A (g.rep x) (g.rep y)
  col3 : ∃ κ : Fin I.n → Fin 3, ∀ x ∈ g.V, ∀ y ∈ g.V, g.A x y → κ x ≠ κ y
  colp : ∀ a ∈ g.Al, a ∉ g.V → ∀ b ∈ g.Al, b ∉ g.V → g.A a b →
    σ (rg P I.n 4 + a.val) ≠ σ (rg P I.n 4 + b.val)
  colr : ∀ a ∈ g.Al, a ∉ g.V → 0 ≤ σ (rg P I.n 4 + a.val) ∧ σ (rg P I.n 4 + a.val) < σ 22
  c0 : 0 ≤ σ 22
  cn : σ 22 ≤ I.n
  card : σ 23 = g.V.card
  nb : σ 24 = NB
  nb0 : rg P I.n 21 ≤ NB
  fresh : ∀ a, NB ≤ a → σ a = 0
def g0 (I : Graph3) : GS I.n := ⟨fun i j => I.G.Adj i j, Finset.univ, Finset.univ, id⟩
def I2 (P : Prm) (I : Graph3) (t : ℕ) (σ : ℕ → ℤ) : Prop :=
  Lay P I.n (STEPof P I.n) σ ∧ σ 24 = rg P I.n 21 ∧
    (∀ s, s < I.n * I.n → σ (rg P I.n 0 + s) = (encGraph I).getD (1 + s) 0) ∧
    (∀ s, s < t → σ (rg P I.n 1 + s) = 1 ∧ σ (rg P I.n 2 + s) = 1 ∧ σ (rg P I.n 3 + s) = s) ∧
    ∀ a, rg P I.n 1 ≤ a → (∀ s, s < t → a ≠ rg P I.n 1 + s ∧ a ≠ rg P I.n 2 + s ∧ a ≠ rg P I.n 3 + s) →
      σ a = 0
theorem init2_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    SHT W INIT2 (fun σ => I1 P I (I.n * I.n) σ ∧ σ 32 = I.n * I.n)
      (fun σ => I2 P I I.n σ ∧ σ 32 = I.n)
      (forCost I.n (Ex.size (.v 21)) (St.cost (St.seqs [.wr (atE 1 (.v 32)) (.c 1),
        .wr (atE 2 (.v 32)) (.c 1), .wr (atE 3 (.v 32)) (.v 32)]))) := by
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have hr1 : rg P I.n 1 = rg P I.n 0 + SZ P I.n := by simp [rg_eq]
  have hr2 : rg P I.n 2 = rg P I.n 0 + 2 * SZ P I.n := by simp [rg_eq]
  have hr3 : rg P I.n 3 = rg P I.n 0 + 3 * SZ P I.n := by simp [rg_eq]
  have hr0 := rg0_eq P I.n
  have hib : 64 ≤ inBase (I.n * I.n + 1) := by unfold inBase; omega
  apply SHT.forL I.n (I2 P I) (by norm_num) (by simp [Ex.depth]) (nat_small hw (by nlinarith))
  · rintro σ ⟨⟨hL, h24, h3, h4, h5⟩, _⟩
    refine ⟨lay_upd31 hL _ (by norm_num), by simp [h24], fun s hs => ?_, fun s hs => by omega,
      fun a ha _ => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h4 s hs
    · rw [Function.update_of_ne (by omega)]; exact h5 a (by nlinarith)
  · rintro j σ _ ⟨hL, _⟩
    obtain ⟨h21, _⟩ := lay_vals hL
    simp only [Ex.ok, Ex.eval, h21]
    exact ⟨by norm_num, trivial⟩
  · rintro j σ z ⟨hL, h24, h3, h4, h5⟩
    refine ⟨lay_upd31 hL _ (by norm_num), by simp [h24], fun s hs => ?_, fun s hs => ?_,
      fun a ha hn => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h3 s hs
    · simp only [Function.update_of_ne (show rg P I.n 1 + s ≠ 32 by omega),
        Function.update_of_ne (show rg P I.n 2 + s ≠ 32 by omega),
        Function.update_of_ne (show rg P I.n 3 + s ≠ 32 by omega)]; exact h4 s hs
    · rw [Function.update_of_ne (by omega)]; exact h5 a ha hn
  · intro t ht
    apply SHT.of_wp rfl _ le_rfl
    rintro σ ⟨⟨hL, h24, h3, h4, h5⟩, h32⟩
    have htS : t ≤ SZ P I.n := by nlinarith
    simp only [St.seqs]
    obtain ⟨ok1, e1⟩ := atE_spec hL hw 1 32 t (by norm_num) (by norm_num) htS h32
    refine wp_wr_eq (rg P I.n 1 + t) ok1 e1 (by omega) (by simp [Ex.ok]; exact W_ne hw) ?_
    set σ1 := Function.update σ (rg P I.n 1 + t) (Ex.eval σ (.c 1)) with hσ1
    have hL1 : Lay P I.n (STEPof P I.n) σ1 := lay_upd31 hL _ (by omega)
    have h321 : σ1 32 = t := by rw [hσ1, Function.update_of_ne (by omega)]; exact h32
    obtain ⟨ok2, e2⟩ := atE_spec hL1 hw 2 32 t (by norm_num) (by norm_num) htS h321
    refine wp_wr_eq (rg P I.n 2 + t) ok2 e2 (by omega) (by simp [Ex.ok]; exact W_ne hw) ?_
    set σ2 := Function.update σ1 (rg P I.n 2 + t) (Ex.eval σ1 (.c 1)) with hσ2
    have hL2 : Lay P I.n (STEPof P I.n) σ2 := lay_upd31 hL1 _ (by omega)
    have h322 : σ2 32 = t := by rw [hσ2, Function.update_of_ne (by omega)]; exact h321
    obtain ⟨ok3, e3⟩ := atE_spec hL2 hw 3 32 t (by norm_num) (by norm_num) htS h322
    refine wp_wr_eq (rg P I.n 3 + t) ok3 e3 (by omega) (by simp [Ex.ok]) ?_
    simp only [Ex.eval, h322]
    have hσ2v : ∀ a, σ2 a = if a = rg P I.n 2 + t then 1 else if a = rg P I.n 1 + t then 1 else σ a := by
      intro a; rw [hσ2, hσ1]; simp only [Function.update_apply, Ex.eval]
    refine ⟨⟨lay_upd31 hL2 _ (by omega), ?_, fun s hs => ?_, fun s hs => ?_, fun a ha hn => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega), hσ2v]; simp only [if_neg (show (24:ℕ) ≠ rg P I.n 2 + t by omega),
        if_neg (show (24:ℕ) ≠ rg P I.n 1 + t by omega)]; exact h24
    · rw [Function.update_of_ne (by omega), hσ2v]
      simp only [if_neg (show rg P I.n 0 + s ≠ rg P I.n 2 + t by nlinarith),
        if_neg (show rg P I.n 0 + s ≠ rg P I.n 1 + t by nlinarith)]; exact h3 s hs
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · obtain ⟨a1, a2, a3⟩ := h4 s hs
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), hσ2v]
          simp only [if_neg (show rg P I.n 1 + s ≠ rg P I.n 2 + t by omega),
            if_neg (show rg P I.n 1 + s ≠ rg P I.n 1 + t by omega)]; exact a1
        · rw [Function.update_of_ne (by omega), hσ2v]
          simp only [if_neg (show rg P I.n 2 + s ≠ rg P I.n 2 + t by omega),
            if_neg (show rg P I.n 2 + s ≠ rg P I.n 1 + t by omega)]; exact a2
        · rw [Function.update_of_ne (by omega), hσ2v]
          simp only [if_neg (show rg P I.n 3 + s ≠ rg P I.n 2 + t by omega),
            if_neg (show rg P I.n 3 + s ≠ rg P I.n 1 + t by omega)]; exact a3
      · subst hs
        refine ⟨?_, ?_, by simp⟩
        · rw [Function.update_of_ne (by omega), hσ2v]
          simp only [if_neg (show rg P I.n 1 + s ≠ rg P I.n 2 + s by omega), if_true]
        · rw [Function.update_of_ne (by omega), hσ2v]; simp
    · have h1 := hn t (by omega)
      rw [Function.update_of_ne h1.2.2, hσ2v, if_neg h1.2.1, if_neg h1.1]
      exact h5 a ha (fun s hs => hn s (by omega))
    · rw [Function.update_of_ne (by omega)]; exact h322
def MI0 (P : Prm) (I : Graph3) (W : ℕ) (σ : ℕ → ℤ) : Prop :=
  MInv P I W σ (g0 I) (rg P I.n 21) ∧ σ 22 = 0 ∧ σ 23 = I.n
theorem initb_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W)
    (hI : ThreeColorable I) :
    SHT W INITB (fun σ => I2 P I I.n σ ∧ σ 32 = I.n) (MI0 P I W) INITB.cost := by
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have hr1 : rg P I.n 1 = rg P I.n 0 + SZ P I.n := by simp [rg_eq]
  have hr2 : rg P I.n 2 = rg P I.n 0 + 2 * SZ P I.n := by simp [rg_eq]
  have hr3 : rg P I.n 3 = rg P I.n 0 + 3 * SZ P I.n := by simp [rg_eq]
  have hr21 : rg P I.n 21 = rg P I.n 0 + 21 * SZ P I.n := by simp [rg_eq]
  have hr0 := rg0_eq P I.n
  have hib : 64 ≤ inBase (I.n * I.n + 1) := by unfold inBase; omega
  apply SHT.of_wp rfl _ le_rfl
  rintro σ ⟨⟨hL, h24, h3, h4, h5⟩, _⟩
  obtain ⟨h21, _⟩ := lay_vals hL
  refine wp_asg_eq (by norm_num) (by simp [Ex.ok]) (wp_asg_eq (by norm_num) (by simp [Ex.ok]) ?_)
  simp only [Ex.eval, Function.update_apply, if_neg (show (21:ℕ) ≠ 22 by norm_num), h21]
  have hv : ∀ a, 31 ≤ a → (Function.update (Function.update σ 22 0) 23 (I.n : ℤ)) a = σ a := by
    intro a ha; simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]
  have hcol := hI.some
  refine ⟨⟨lay_upd (lay_upd hL _ (by omega)) _ (by omega), hw, fun i j => ?_, fun i j h => h.symm,
    fun i h => h.ne rfl, fun i => ?_, fun i => ?_, subset_refl _, fun w => ?_, fun w => by simp [g0],
    fun x y h => h, ⟨hcol, fun x _ y _ h => hcol.valid h⟩, fun a ha hav => by simp [g0] at hav,
    fun a ha hav => by simp [g0] at hav, by simp, by simp, by simp [g0], by simp [h24], le_rfl,
    fun a ha => ?_⟩, by simp, by simp⟩
  · have hij : i.val * I.n + j.val < I.n * I.n := by
      have := i.isLt; have := j.isLt; nlinarith
    rw [hv _ (by omega), add_assoc, h3 _ hij, encGraph_get]; rfl
  · rw [hv _ (by omega)]; simp [(h4 i.val i.isLt).1, g0]
  · rw [hv _ (by omega)]; simp [(h4 i.val i.isLt).2.1, g0]
  · rw [hv _ (by omega)]; simp [(h4 w.val w.isLt).2.2, g0]
  · rw [hv _ (by omega)]; exact h5 a (by omega) (fun s hs => by omega)
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
theorem setup_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W) :
    SHT W (SETUP P) (PreS (encGraph I)) (SUP P I)
      ((SETA P).cost + (forCost (Eof P I.n) 1 (St.cost (.asg 36 (.mul (.c 2) (.v 36)))) +
        (SETB P).cost)) :=
  SHT.seq (seta_sht P I W hw) (SHT.seq (sloop_sht P I W hw) (setb_sht P I W hw))
def Tsi (P : Prm) (n : ℕ) : ℕ :=
  ((SETA P).cost + (forCost (Eof P n) 1 (St.cost (.asg 36 (.mul (.c 2) (.v 36)))) + (SETB P).cost)) +
  (forCost (n * n) (Ex.size (.mul (.v 21) (.v 21)))
        (St.cost (.wr (.add (.v 30) (.v 32)) (.rd (.add (.add (.v 17) (.c 1)) (.v 32))))) +
    (forCost n (Ex.size (.v 21)) (St.cost (St.seqs [.wr (atE 1 (.v 32)) (.c 1),
        .wr (atE 2 (.v 32)) (.c 1), .wr (atE 3 (.v 32)) (.v 32)])) + INITB.cost))
theorem si_sht (P : Prm) (I : Graph3) (W : ℕ) (hw : WOK P I.n (STEPof P I.n) W)
    (hI : ThreeColorable I) : SHT W (SI P) (PreS (encGraph I)) (MI0 P I W) (Tsi P I.n) :=
  SHT.seq (setup_sht P I W hw) (SHT.seq (init1_sht P I W hw) (SHT.seq (init2_sht P I W hw)
    (initb_sht P I W hw hI)))
theorem IsSet_agree {σ0 σ : ℕ → ℤ} {b n : ℕ} {S : Finset (Fin n)} (h : IsSet σ0 b n S)
    (hag : ∀ i : Fin n, σ (b + i.val) = σ0 (b + i.val)) : IsSet σ b n S :=
  fun i => (hag i).trans (h i)
theorem IsMat_agree {σ0 σ : ℕ → ℤ} {b n : ℕ} {A : Fin n → Fin n → Prop} (h : IsMat σ0 b n A)
    (hag : ∀ i j : Fin n, σ (b + i.val * n + j.val) = σ0 (b + i.val * n + j.val)) : IsMat σ b n A :=
  fun i j => (hag i j).trans (h i j)
theorem lay_agree {P : Prm} {n STEP : ℕ} {σ0 σ : ℕ → ℤ} (h : Lay P n STEP σ0)
    (hag : ∀ a, a ≤ 30 → σ a = σ0 a) : Lay P n STEP σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hag _ (by norm_num)]; exact h1, by rw [hag _ (by norm_num)]; exact h2,
    by rw [hag _ (by norm_num)]; exact h3, by rw [hag _ (by norm_num)]; exact h4,
    by rw [hag _ (by norm_num)]; exact h5, by rw [hag _ (by norm_num)]; exact h6,
    by rw [hag _ (by norm_num)]; exact h7⟩
theorem fin_mul_lt {n : ℕ} (i j : Fin n) : i.val * n + j.val < n * n := by
  have := i.isLt; have := j.isLt; nlinarith
theorem rgk (P : Prm) (n k : ℕ) : rg P n k = rg P n 0 + k * SZ P n := by simp [rg_eq]
theorem rg0_ge (P : Prm) (n : ℕ) : 81 ≤ rg P n 0 := by rw [rg0_eq]; unfold inBase; omega
theorem rg0_ge3 (P : Prm) (n : ℕ) (hn : 3 ≤ n) : 234 ≤ rg P n 0 := by
  rw [rg0_eq]; unfold inBase; nlinarith
def FinI (P : Prm) (I : Graph3) (W : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ (g : GS I.n) (NB : ℕ), MInv P I W σ g NB ∧ g.V = ∅
def TI (P : Prm) (I : Graph3) (σ0 : ℕ → ℤ) (t : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, a ≠ 32 → (∀ s, s < t → a ≠ rg P I.n 2 + s ∧ a ≠ rg P I.n 4 + s) → σ a = σ0 a) ∧
    ∀ s, s < t → σ (rg P I.n 2 + s) = 0 ∧ σ (rg P I.n 4 + s) = s
theorem triv1_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (h0 : MI0 P I W σ0) :
    SHT W TRIV1 (· = σ0) (fun σ => TI P I σ0 I.n σ ∧ σ 32 = I.n)
      (forCost I.n (Ex.size (.v 21)) (St.cost (.seq (.wr (atE 2 (.v 32)) (.c 0))
        (.wr (atE 4 (.v 32)) (.v 32))))) := by
  have hM := h0.1
  have hw := hM.wok
  have hL0 := hM.lay
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have hr2 := rgk P I.n 2
  have hr4 := rgk P I.n 4
  apply SHT.forL I.n (TI P I σ0) (by norm_num) (by simp [Ex.depth]) (nat_small hw (by nlinarith))
  · rintro σ rfl
    exact ⟨fun a ha _ => by rw [Function.update_of_ne ha], fun s hs => by omega⟩
  · rintro j σ _ ⟨hag, _⟩
    have := hL0.2.2.2.1
    simp only [Ex.ok, Ex.eval]
    exact ⟨by norm_num, by rw [hag 21 (by norm_num) (fun s _ => ⟨by omega, by omega⟩), this]⟩
  · rintro j σ z ⟨hag, hv⟩
    refine ⟨fun a ha hn => ?_, fun s hs => ?_⟩
    · rw [Function.update_of_ne ha]; exact hag a ha hn
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hv s hs
  · intro t ht
    apply SHT.of_wp rfl _ le_rfl
    rintro σ ⟨⟨hag, hv⟩, h32⟩
    have hL : Lay P I.n (STEPof P I.n) σ :=
      lay_agree hL0 (fun a ha => hag a (by omega) (fun s _ => ⟨by omega, by omega⟩))
    have htS : t ≤ SZ P I.n := by nlinarith
    obtain ⟨ok1, e1⟩ := atE_spec hL hw 2 32 t (by norm_num) (by norm_num) htS h32
    refine wp_wr_eq (rg P I.n 2 + t) ok1 e1 (by omega) (by simp [Ex.ok]) ?_
    set σ1 := Function.update σ (rg P I.n 2 + t) (Ex.eval σ (.c 0)) with hσ1
    have hL1 : Lay P I.n (STEPof P I.n) σ1 := lay_upd31 hL _ (by omega)
    have h321 : σ1 32 = t := by rw [hσ1, Function.update_of_ne (by omega)]; exact h32
    obtain ⟨ok2, e2⟩ := atE_spec hL1 hw 4 32 t (by norm_num) (by norm_num) htS h321
    refine wp_wr_eq (rg P I.n 4 + t) ok2 e2 (by omega) (by simp [Ex.ok]) ?_
    simp only [Ex.eval, h321]
    refine ⟨⟨fun a ha hn => ?_, fun s hs => ?_⟩, ?_⟩
    · have h1 := hn t (by omega)
      rw [Function.update_of_ne h1.2, hσ1, Function.update_of_ne h1.1]
      exact hag a ha (fun s hs => hn s (by omega))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hσ1,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hv s hs
      · subst hs
        refine ⟨?_, by simp⟩
        rw [Function.update_of_ne (by omega), hσ1]; simp [Ex.eval]
    · rw [Function.update_of_ne (by omega)]; exact h321
theorem SHT.of_forall {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T :=
  fun σ hσ => h σ hσ σ rfl
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
def Dn (P : Prm) (n : ℕ) : ℝ := Kc P * softPower P.α P.k n
def eps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 2)
def Hp (P : Prm) (n : ℕ) (σ : ℕ → ℤ) : Prop :=
  ((σ 23 : ℝ) ≤ n * (1 - 1 / Dn P n) ^ (σ 22).toNat) ∧
    ((σ 22).toNat = 0 ∨ 1 ≤ (n : ℝ) * (1 - 1 / Dn P n) ^ ((σ 22).toNat - 1))
def CBp (P : Prm) (n : ℕ) (σ : ℕ → ℤ) : Prop :=
  (σ 22 : ℝ) ≤ (Kc P + 1) * softPower P.α (P.k + 1) n
def ind (p : Prop) : ℝ := if p then 1 else 0
def pot (P : Prm) (n j : ℕ) (σ : ℕ → ℤ) : ℝ := ind (Hp P n σ) - ((n - j : ℕ) : ℝ) * eps n
theorem Kc_ge (P : Prm) : 2 ≤ Kc P := by
  unfold Kc M0
  have : (2 : ℝ) ≤ ((2 * P.n0 + 2 : ℕ) : ℝ) := by push_cast; have := P.n0.cast_nonneg (α := ℝ); linarith
  exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
theorem log_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
theorem softPower_ge_one (α : ℝ) (k n : ℕ) (hα : 0 < α) (hn : 1 ≤ n) : 1 ≤ softPower α k n := by
  unfold softPower
  have h1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hn) hα.le
  have h2 : 1 ≤ Real.log ((n : ℝ) + 2) ^ k := one_le_pow₀ (log_ge_one n hn)
  nlinarith
theorem softPower_nonneg (α : ℝ) (k n : ℕ) : 0 ≤ softPower α k n := by
  unfold softPower
  have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by have := n.cast_nonneg (α := ℝ); linarith)
  positivity
theorem Dn_ge (P : Prm) (hP : Ok P) (n : ℕ) (hn : 1 ≤ n) : 2 ≤ Dn P n := by
  unfold Dn
  have := Kc_ge P
  have := softPower_ge_one P.α P.k n hP.hα0 hn
  nlinarith
theorem H_CB (P : Prm) (hP : Ok P) (n : ℕ) (hn : 1 ≤ n) (σ : ℕ → ℤ) (h0 : 0 ≤ σ 22)
    (h : Hp P n σ) : CBp P n σ := by
  unfold CBp
  have hc : (σ 22 : ℝ) = ((σ 22).toNat : ℝ) := by
    have e := Int.toNat_of_nonneg h0; exact_mod_cast e.symm
  rw [hc]
  obtain ⟨hA, hB⟩ := h
  generalize (σ 22).toNat = c at hA hB ⊢
  have hD := Dn_ge P hP n hn
  have hsp := softPower_ge_one P.α (P.k + 1) n hP.hα0 hn
  have hK := Kc_ge P
  rcases hB with h2 | h2
  · rw [h2]; push_cast; nlinarith
  · have hD0 : 0 < Dn P n := by linarith
    have hq0 : 0 ≤ 1 - 1 / Dn P n := by
      rw [sub_nonneg, div_le_one hD0]; linarith
    have hq1 : 1 - 1 / Dn P n ≤ Real.exp (-(1 / Dn P n)) := by
      have := Real.add_one_le_exp (-(1 / Dn P n)); linarith
    have hpow : (1 - 1 / Dn P n) ^ (c - 1) ≤ Real.exp (-((c - 1 : ℕ) / Dn P n)) := by
      calc (1 - 1 / Dn P n) ^ (c - 1) ≤ Real.exp (-(1 / Dn P n)) ^ (c - 1) :=
            pow_le_pow_left₀ hq0 hq1 _
        _ = Real.exp (-((c - 1 : ℕ) / Dn P n)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : 1 ≤ (n : ℝ) * Real.exp (-((c - 1 : ℕ) / Dn P n)) :=
      le_trans h2 (mul_le_mul_of_nonneg_left hpow hn0.le)
    have h4 : Real.exp (((c - 1 : ℕ) : ℝ) / Dn P n) ≤ n := by
      have e := Real.exp_add (((c - 1 : ℕ) : ℝ) / Dn P n) (-((c - 1 : ℕ) / Dn P n))
      rw [add_neg_cancel, Real.exp_zero] at e
      have hpos := Real.exp_pos (((c - 1 : ℕ) : ℝ) / Dn P n)
      nlinarith
    have h5 : ((c - 1 : ℕ) : ℝ) / Dn P n ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr h4
    have h6 : ((c - 1 : ℕ) : ℝ) ≤ Dn P n * Real.log n := by
      rwa [div_le_iff₀ hD0, mul_comm] at h5
    have h7 : Real.log n ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hn0 (by linarith)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hsp0 : 0 ≤ softPower P.α P.k n := softPower_nonneg _ _ _
    have h8 : Dn P n * Real.log n ≤ Kc P * softPower P.α (P.k + 1) n := by
      unfold Dn softPower
      rw [pow_succ]
      have hk0 : 0 ≤ (n : ℝ) ^ P.α * Real.log ((n : ℝ) + 2) ^ P.k := by
        have : 0 ≤ Real.log ((n : ℝ) + 2) := le_trans hlog0 h7; positivity
      have : (n : ℝ) ^ P.α * Real.log ((n : ℝ) + 2) ^ P.k * Real.log n ≤
          (n : ℝ) ^ P.α * Real.log ((n : ℝ) + 2) ^ P.k * Real.log ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left h7 hk0
      have hK0 : 0 ≤ Kc P := by linarith
      nlinarith
    have hc1 : (c : ℝ) ≤ ((c - 1 : ℕ) : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    nlinarith
theorem H_init (P : Prm) (n : ℕ) (σ : ℕ → ℤ) (h22 : σ 22 = 0) (h23 : σ 23 = n) : Hp P n σ := by
  refine ⟨?_, Or.inl (by simp [h22])⟩
  simp [h22, h23]
theorem H_merge (P : Prm) (n : ℕ) (σ σ' : ℕ → ℤ) (h : Hp P n σ) (h22 : σ' 22 = σ 22)
    (h23 : σ' 23 ≤ σ 23) : Hp P n σ' := by
  refine ⟨?_, ?_⟩
  · rw [h22]; have : (σ' 23 : ℝ) ≤ σ 23 := by exact_mod_cast h23
    exact le_trans this h.1
  · rw [h22]; exact h.2
theorem H_colour (P : Prm) (hP : Ok P) (n : ℕ) (hn : 1 ≤ n) (σ σ' : ℕ → ℤ) (c v s : ℕ)
    (h : Hp P n σ) (h22 : σ 22 = c) (h23 : σ 23 = v) (h22' : σ' 22 = (c + 1 : ℕ))
    (h23' : σ' 23 = (v - s : ℕ)) (hsv : s ≤ v) (hv : 1 ≤ v) (hbig : (v : ℝ) ≤ Dn P n * s) :
    Hp P n σ' := by
  have hD := Dn_ge P hP n hn
  have hD0 : 0 < Dn P n := by linarith
  have hq0 : 0 ≤ 1 - 1 / Dn P n := by rw [sub_nonneg, div_le_one hD0]; linarith
  obtain ⟨h1, _⟩ := h
  rw [h22, h23] at h1
  simp only [Int.toNat_natCast, Int.cast_natCast] at h1
  refine ⟨?_, Or.inr ?_⟩
  · rw [h22', h23']
    simp only [Int.toNat_natCast, Int.cast_natCast]
    rw [Nat.cast_sub hsv, pow_succ]
    have : (v : ℝ) - s ≤ v * (1 - 1 / Dn P n) := by
      have : (v : ℝ) / Dn P n ≤ s := by rw [div_le_iff₀ hD0]; linarith
      have e : (v : ℝ) * (1 - 1 / Dn P n) = v - v / Dn P n := by ring
      rw [e]; linarith
    calc (v : ℝ) - s ≤ v * (1 - 1 / Dn P n) := this
      _ ≤ n * (1 - 1 / Dn P n) ^ c * (1 - 1 / Dn P n) := mul_le_mul_of_nonneg_right h1 hq0
      _ = _ := by ring
  · rw [h22']
    simp only [Int.toNat_natCast, Nat.add_sub_cancel]
    have : (1 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
theorem eps_bound (n : ℕ) : (1 : ℝ) - 1 / n ≤ 1 - n * eps n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hsq : n * n ≤ 2 ^ (n + 2) := by
    induction n with
    | zero => norm_num
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; norm_num
      · have := ih h0
        rw [pow_succ]
        rcases Nat.lt_or_ge m 3 with h3 | h3
        · interval_cases m <;> norm_num
        · nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  unfold eps
  have : (n : ℝ) * (1 / 2) ^ (n + 2) ≤ 1 / n := by
    rw [le_div_iff₀ hn, one_div, inv_pow]
    have h2 : (0 : ℝ) < 2 ^ (n + 2) := by positivity
    have : ((n * n : ℕ) : ℝ) ≤ ((2 ^ (n + 2) : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at this
    field_simp
    nlinarith
  linarith
end MM
end RecGaussColoring.Main.B2R
namespace RecGaussColoring.Main.B2R
namespace MM
theorem lay_agree' {P : Prm} {n STEP : ℕ} {σ0 σ : ℕ → ℤ} (h : Lay P n STEP σ0)
    (hag : ∀ a, (a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 21 ∨ a = 25 ∨ a = 29 ∨ a = 30) → σ a = σ0 a) :
    Lay P n STEP σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hag 16 (by simp)]; exact h1, by rw [hag 17 (by simp)]; exact h2,
    by rw [hag 18 (by simp)]; exact h3, by rw [hag 21 (by simp)]; exact h4,
    by rw [hag 25 (by simp)]; exact h5, by rw [hag 29 (by simp)]; exact h6,
    by rw [hag 30 (by simp)]; exact h7⟩
def MS0 (P : Prm) (n a : ℕ) : Prop :=
  (a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 25 ∨ a = 29 ∨ a = 30) ∨
    (rg P n 0 ≤ a ∧ a < rg P n 0 + 5 * SZ P n)
theorem MInv_agree {P : Prm} {I : Graph3} {W : ℕ} {σ0 σ : ℕ → ℤ} {g : GS I.n} {NB NB' : ℕ}
    (h : MInv P I W σ0 g NB) (hNB : NB ≤ NB') (h24 : σ 24 = NB') (hfr : ∀ a, NB' ≤ a → σ a = 0)
    (hag : ∀ a, MS0 P I.n a → σ a = σ0 a) : MInv P I W σ g NB' := by
  have hS := SZ_ge P I.n
  have e1 := rgk P I.n 1
  have e2 := rgk P I.n 2
  have e3 := rgk P I.n 3
  have e4 := rgk P I.n 4
  refine ⟨lay_agree' h.lay (fun a ha => hag a (Or.inl (by omega))), h.wok, ?_, h.symm, h.irr, ?_,
    ?_, h.vsub, ?_, h.repal, h.adj, h.col3, ?_, ?_, ?_, ?_, ?_, h24, le_trans h.nb0 hNB, hfr⟩
  · intro i j
    have := fin_mul_lt i j
    rw [hag _ (Or.inr ⟨by omega, by omega⟩)]; exact h.mat i j
  · intro i; have := i.isLt
    rw [hag _ (Or.inr ⟨by omega, by omega⟩)]; exact h.al i
  · intro i; have := i.isLt
    rw [hag _ (Or.inr ⟨by omega, by omega⟩)]; exact h.vset i
  · intro i; have := i.isLt
    rw [hag _ (Or.inr ⟨by omega, by omega⟩)]; exact h.rep i
  · intro a ha hav b hb hbv hab
    have := a.isLt; have := b.isLt
    rw [hag _ (Or.inr ⟨by omega, by omega⟩), hag (rg P I.n 4 + b.val) (Or.inr ⟨by omega, by omega⟩)]
    exact h.colp a ha hav b hb hbv hab
  · intro a ha hav
    have := a.isLt
    rw [hag _ (Or.inr ⟨by omega, by omega⟩), hag 22 (Or.inl (by omega))]
    exact h.colr a ha hav
  · rw [hag 22 (Or.inl (by omega))]; exact h.c0
  · rw [hag 22 (Or.inl (by omega))]; exact h.cn
  · rw [hag 23 (Or.inl (by omega))]; exact h.card
theorem MInv_upd {P : Prm} {I : Graph3} {W : ℕ} {σ : ℕ → ℤ} {g : GS I.n} {NB : ℕ}
    (h : MInv P I W σ g NB) (a : ℕ) (z : ℤ) (ha1 : 31 ≤ a) (ha2 : a < 81) :
    MInv P I W (Function.update σ a z) g NB := by
  have h81 := rg0_ge P I.n
  have hr := rgk P I.n 21
  have hNB := h.nb0
  refine MInv_agree h le_rfl ?_ (fun b hb => ?_) (fun b hb => ?_)
  · rw [Function.update_of_ne (by omega)]; exact h.nb
  · rw [Function.update_of_ne (by omega)]; exact h.fresh b hb
  · rw [Function.update_of_ne]; unfold MS0 at hb; omega
theorem PSHT_of_forall {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  unfold PSHT PT at *
  intro m hm
  obtain ⟨σ, hP, hA⟩ := hm
  exact h σ hP m ⟨σ, rfl, hA⟩
theorem PSHT_shift {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : PSHT W s P Q f g K T) (a : ℝ) :
    PSHT W s P Q (fun σ => f σ + a) (fun σ => g σ + a) K T := by
  unfold PSHT PT at *
  intro m hm
  obtain ⟨h1, h2⟩ := h m hm
  refine ⟨h1, fun F hF => ?_⟩
  have e := ex_add (m.coinsRead + K) (fun c => f (F c).reg) (fun _ => a)
  rw [ex_const] at e
  have := h2 F hF
  show g m.reg + a ≤ ex (m.coinsRead + K) (fun c => f (F c).reg + a)
  rw [e]; linarith
theorem PSHT_const {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : PSHT W s P Q f g K T) (a : ℝ) : PSHT W s P Q (fun _ => a) (fun _ => a) K T := by
  unfold PSHT PT at *
  intro m hm
  obtain ⟨h1, _⟩ := h m hm
  exact ⟨h1, fun F _ => le_of_eq (ex_const _ _).symm⟩
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]
theorem IsSet_unique {σ : ℕ → ℤ} {b n : ℕ} {S S' : Finset (Fin n)} (h : IsSet σ b n S)
    (h' : IsSet σ b n S') : S = S' := by
  ext i
  have := (h i).symm.trans (h' i)
  by_cases a : i ∈ S <;> by_cases a' : i ∈ S' <;> simp_all
theorem rgE_spec {P : Prm} {n W : ℕ} {σ : ℕ → ℤ} (hL : Lay P n (STEPof P n) σ)
    (hw : WOK P n (STEPof P n) W) (k : ℕ) (hk : k ≤ 21) :
    (rgE k).ok W σ ∧ (rgE k).eval σ = ((rg P n k : ℕ) : ℤ) := by
  obtain ⟨_, _, h29, h30, _⟩ := lay_vals hL
  have hSN := SZ_le_NB P n (STEPof P n)
  have hNB := NBmax_ge P n (STEPof P n)
  have hr0 : rg P n k = rg P n 0 + k * SZ P n := rgk P n k
  have hkS : k * SZ P n ≤ rg P n 21 := by
    simp only [rg_eq]; have := Nat.mul_le_mul_right (SZ P n) hk; omega
  have hk' : rg P n k ≤ rg P n 21 := by
    simp only [rg_eq]; have := Nat.mul_le_mul_right (SZ P n) hk; omega
  simp only [rgE, Ex.ok, Ex.eval, h29, h30]
  refine ⟨⟨by norm_num, ⟨nat_small hw (by omega), by norm_num,
    int_small hw (k * SZ P n) (by push_cast; ring) (by omega)⟩,
    int_small hw (rg P n k) (by rw [hr0]; push_cast; ring) (by omega)⟩, by rw [hr0]; push_cast; ring⟩
def LI (P : Prm) (I : Graph3) (W : ℕ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  3 ≤ I.n ∧ ∃ (g : GS I.n) (NB : ℕ), MInv P I W σ g NB ∧ g.V.card ≤ I.n - j ∧ σ 22 ≤ j ∧
    NB ≤ rg P I.n 21 + j * ((2 * I.n + 3) * STEPof P I.n)
def gT (I : Graph3) : GS I.n := ⟨fun i j => I.G.Adj i j, ∅, Finset.univ, id⟩
theorem triv_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (h0 : MI0 P I W σ0) :
    SHT W TRIV (· = σ0) (fun σ => FinI P I W σ ∧ σ 22 = I.n)
      (forCost I.n (Ex.size (.v 21)) (St.cost (.seq (.wr (atE 2 (.v 32)) (.c 0))
        (.wr (atE 4 (.v 32)) (.v 32)))) + TRIVB.cost) := by
  refine SHT.seq (triv1_sht P I W σ0 h0) (SHT.of_wp rfl ?_ le_rfl)
  rintro σ ⟨⟨hag, hv⟩, h32⟩
  have hM := h0.1
  have hw := hM.wok
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e1 := rgk P I.n 1
  have e2 := rgk P I.n 2
  have e3 := rgk P I.n 3
  have e4 := rgk P I.n 4
  have e21 := rgk P I.n 21
  have hag' : ∀ a, a ≠ 32 → ¬ (rg P I.n 2 ≤ a ∧ a < rg P I.n 2 + I.n) →
      ¬ (rg P I.n 4 ≤ a ∧ a < rg P I.n 4 + I.n) → σ a = σ0 a :=
    fun a h1 h2 h3 => hag a h1 (fun s hs => ⟨by omega, by omega⟩)
  have h21 : σ 21 = I.n := by
    rw [hag' 21 (by norm_num) (by omega) (by omega)]; exact hM.lay.2.2.2.1
  refine wp_asg_eq (by norm_num) (by simp [Ex.ok]) (wp_asg_eq (by norm_num) (by simp [Ex.ok]) ?_)
  simp only [Ex.eval, h21]
  set σ' := Function.update (Function.update σ 22 (I.n : ℤ)) 23 0 with hσ'
  have hv' : ∀ a, a ≠ 22 → a ≠ 23 → σ' a = σ a := by
    intro a h1 h2; rw [hσ', Function.update_of_ne h2, Function.update_of_ne h1]
  have hfar : ∀ a, a ≠ 22 → a ≠ 23 → a ≠ 32 → ¬ (rg P I.n 2 ≤ a ∧ a < rg P I.n 2 + I.n) →
      ¬ (rg P I.n 4 ≤ a ∧ a < rg P I.n 4 + I.n) → σ' a = σ0 a :=
    fun a h1 h2 h3 h4 h5 => (hv' a h1 h2).trans (hag' a h3 h4 h5)
  have h22 : σ' 22 = I.n := by rw [hσ', Function.update_of_ne (by norm_num)]; simp
  have h23 : σ' 23 = 0 := by rw [hσ']; simp
  refine ⟨⟨gT I, rg P I.n 21, ⟨?_, hw, ?_, fun i j h => h.symm, fun i => I.G.irrefl, ?_, ?_,
    Finset.empty_subset _, ?_, fun w => Finset.mem_univ _, fun x y h => h,
    ⟨fun _ => 0, by simp [gT]⟩, ?_, ?_, by rw [h22]; positivity, by rw [h22], by rw [h23]; simp [gT],
    ?_, le_rfl, ?_⟩, rfl⟩, h22⟩
  · exact lay_agree' hM.lay (fun a ha => hfar a (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i j
    have := fin_mul_lt i j
    rw [hfar _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.mat i j
  · intro i; have := i.isLt
    rw [hfar _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.al i
  · intro i; have := i.isLt
    rw [hv' _ (by omega) (by omega), (hv i.val i.isLt).1]; simp [gT]
  · intro i; have := i.isLt
    rw [hfar _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.rep i
  · intro a _ _ b _ _ hab
    rw [hv' _ (by omega) (by omega), (hv a.val a.isLt).2, hv' _ (by omega) (by omega),
      (hv b.val b.isLt).2]
    have : a ≠ b := fun e => by subst e; exact I.G.irrefl hab
    exact fun e => this (Fin.ext (by exact_mod_cast e))
  · intro a _ _
    rw [hv' _ (by omega) (by omega), (hv a.val a.isLt).2, h22]
    exact ⟨by positivity, by exact_mod_cast a.isLt⟩
  · rw [hfar _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.nb
  · intro a ha
    rw [hfar _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hM.fresh a ha
theorem triv_CB (P : Prm) (hP : Ok P) (n : ℕ) (hn : n ≤ 2) (σ : ℕ → ℤ) (h22 : σ 22 = n) :
    CBp P n σ := by
  unfold CBp
  rw [h22]
  push_cast
  have hK := Kc_ge P
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
    have := softPower_nonneg P.α (P.k + 1) 0
    positivity
  · have := softPower_ge_one P.α (P.k + 1) n hP.hα0 h
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    nlinarith
theorem ofFn_getD {n : ℕ} (f : Fin n → ℤ) (i : Fin n) : (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
def outL (P : Prm) (I : Graph3) (σ0 : ℕ → ℤ) (g : GS I.n) : List ℤ :=
  List.ofFn fun w : Fin I.n => σ0 (rg P I.n 4 + (g.rep w).val)
def OI (P : Prm) (I : Graph3) (σ0 : ℕ → ℤ) (g : GS I.n) (t : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, a ≠ 32 → (∀ s, s < t → a ≠ rg P I.n 20 + 1 + s) → σ a = σ0 a) ∧
    ∀ w : Fin I.n, w.val < t → σ (rg P I.n 20 + 1 + w.val) = σ0 (rg P I.n 4 + (g.rep w).val)
def Good (P : Prm) (I : Graph3) (out : List ℤ) : Prop :=
  GoodColoring I out ((Kc P + 1) * softPower P.α (P.k + 1) I.n)
theorem out1_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (g : GS I.n) (NB : ℕ)
    (hM : MInv P I W σ0 g NB) :
    SHT W OUT1 (· = σ0) (fun σ => OI P I σ0 g I.n σ ∧ σ 32 = I.n)
      (forCost I.n (Ex.size (.v 21)) (St.cost (.wr (.add (atE 20 (.v 32)) (.c 1))
        (.rd (.add (rgE 4) (.rd (atE 3 (.v 32)))))))) := by
  have hw := hM.wok
  have hL0 := hM.lay
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e3 := rgk P I.n 3
  have e4 := rgk P I.n 4
  have e20 := rgk P I.n 20
  have e21 := rgk P I.n 21
  apply SHT.forL I.n (OI P I σ0 g) (by norm_num) (by simp [Ex.depth]) (nat_small hw (by nlinarith))
  · rintro σ rfl
    exact ⟨fun a ha _ => by rw [Function.update_of_ne ha], fun w hw' => by omega⟩
  · rintro j σ _ ⟨hag, _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hag 21 (by norm_num) (fun s _ => by omega)]; exact hL0.2.2.2.1
  · rintro j σ z ⟨hag, hv⟩
    refine ⟨fun a ha hn => ?_, fun w hw' => ?_⟩
    · rw [Function.update_of_ne ha]; exact hag a ha hn
    · rw [Function.update_of_ne (by omega)]; exact hv w hw'
  · intro t ht
    apply SHT.of_wp rfl _ le_rfl
    rintro σ ⟨⟨hag, hv⟩, h32⟩
    have hL : Lay P I.n (STEPof P I.n) σ :=
      lay_agree hL0 (fun a ha => hag a (by omega) (fun s _ => by omega))
    have htS : t ≤ SZ P I.n := by nlinarith
    obtain ⟨ok1, e1⟩ := atE_spec hL hw 20 32 t (by norm_num) (by norm_num) htS h32
    obtain ⟨ok3, e3'⟩ := atE_spec hL hw 3 32 t (by norm_num) (by norm_num) htS h32
    obtain ⟨okr, er⟩ := rgE_spec hL hw 4 (by norm_num)
    have hrep : σ (rg P I.n 3 + t) = ((g.rep ⟨t, ht⟩ : ℕ) : ℤ) := by
      rw [hag _ (by omega) (fun s _ => by omega)]; exact hM.rep ⟨t, ht⟩
    have hrl := (g.rep ⟨t, ht⟩).isLt
    refine wp_wr_eq (rg P I.n 20 + 1 + t) ⟨ok1, by simp [Ex.ok]; exact W_ne hw,
      int_small hw (rg P I.n 20 + t + 1) (by rw [e1]; simp only [Ex.eval]; push_cast; ring) (by omega)⟩
      (by simp only [Ex.eval]; rw [e1]; push_cast; ring) (by omega) ?_ ?_
    · simp only [Ex.ok, Ex.eval]
      rw [e3', toNat_nat, hrep, er]
      exact ⟨⟨okr, ⟨ok3, by omega⟩, int_small hw (rg P I.n 4 + (g.rep ⟨t, ht⟩).val)
        (by push_cast; ring) (by omega)⟩, by push_cast; omega⟩
    · have hval : Ex.eval σ (.rd (.add (rgE 4) (.rd (atE 3 (.v 32))))) =
          σ0 (rg P I.n 4 + (g.rep ⟨t, ht⟩).val) := by
        simp only [Ex.eval]
        rw [e3', toNat_nat, hrep, er,
          show ((rg P I.n 4 : ℕ) : ℤ) + (((g.rep ⟨t, ht⟩ : Fin I.n) : ℕ) : ℤ) =
            ((rg P I.n 4 + (g.rep ⟨t, ht⟩).val : ℕ) : ℤ) by push_cast; ring, toNat_nat]
        exact hag _ (by omega) (fun s _ => by omega)
      rw [hval]
      refine ⟨⟨fun a ha hn => ?_, fun w hw' => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (hn t (by omega))]
        exact hag a ha (fun s hs => hn s (by omega))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hw' | hw'
        · rw [Function.update_of_ne (by omega)]; exact hv w hw'
        · have : w = ⟨t, ht⟩ := Fin.ext hw'
          subst this; simp
      · rw [Function.update_of_ne (by omega)]; exact h32
theorem out_sht (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (g : GS I.n) (NB : ℕ)
    (hM : MInv P I W σ0 g NB) :
    SHT W OUT (· = σ0) (fun σ => PostS W (outL P I σ0 g) σ)
      (forCost I.n (Ex.size (.v 21)) (St.cost (.wr (.add (atE 20 (.v 32)) (.c 1))
        (.rd (.add (rgE 4) (.rd (atE 3 (.v 32))))))) + OUTB.cost) := by
  refine SHT.seq (out1_sht P I W σ0 g NB hM) (SHT.of_wp rfl ?_ le_rfl)
  rintro σ ⟨⟨hag, hv⟩, h32⟩
  have hw := hM.wok
  have hL0 := hM.lay
  have hSN := SZ_le_NB P I.n (STEPof P I.n)
  have hNB := NBmax_ge P I.n (STEPof P I.n)
  have hS := SZ_ge P I.n
  have h81 := rg0_ge P I.n
  have e20 := rgk P I.n 20
  have e21 := rgk P I.n 21
  have hL : Lay P I.n (STEPof P I.n) σ :=
    lay_agree hL0 (fun a ha => hag a (by omega) (fun s _ => by omega))
  obtain ⟨h21, _⟩ := lay_vals hL
  obtain ⟨okr, er⟩ := rgE_spec hL hw 20 (by norm_num)
  refine wp_wr_eq (rg P I.n 20) okr er (by omega) (by simp [Ex.ok]) ?_
  set σ1 := Function.update σ (rg P I.n 20) (Ex.eval σ (.v 21)) with hσ1
  have hL1 : Lay P I.n (STEPof P I.n) σ1 := lay_upd31 hL _ (by omega)
  obtain ⟨okr1, er1⟩ := rgE_spec hL1 hw 20 (by norm_num)
  refine wp_asg_eq (by norm_num) okr1 ?_
  rw [er1]
  refine ⟨rg P I.n 20, by simp, ?_, by omega, nat_small hw (by omega), ?_, fun i hi => ?_⟩
  · simp [outL]; omega
  · rw [Function.update_of_ne (by omega), hσ1]; simp [Ex.eval, h21, outL]
  · simp only [outL, List.length_ofFn] at hi
    rw [Function.update_of_ne (by omega), hσ1, Function.update_of_ne (by omega),
      hv ⟨i, hi⟩ hi]
    simp only [outL]; rw [ofFn_getD (fun w : Fin I.n => σ0 (rg P I.n 4 + (g.rep w).val)) ⟨i, hi⟩]
theorem outL_good (P : Prm) (I : Graph3) (W : ℕ) (σ0 : ℕ → ℤ) (g : GS I.n) (NB : ℕ)
    (hM : MInv P I W σ0 g NB) (hV : g.V = ∅) (hC : CBp P I.n σ0) : Good P I (outL P I σ0 g) := by
  refine ⟨by simp [outL], fun i j hij => ?_, ?_⟩
  · simp only [outL]; rw [ofFn_getD, ofFn_getD]
    exact hM.colp _ (hM.repal i) (by simp [hV]) _ (hM.repal j) (by simp [hV]) (hM.adj i j hij)
  · have hsub : (outL P I σ0 g).toFinset ⊆ Finset.Ico (0 : ℤ) (σ0 22) := by
      intro z hz
      simp only [outL, List.mem_toFinset, List.mem_ofFn] at hz
      obtain ⟨w, rfl⟩ := hz
      obtain ⟨h1, h2⟩ := hM.colr _ (hM.repal w) (by simp [hV])
      exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    have hc := Finset.card_le_card hsub
    rw [Int.card_Ico, sub_zero] at hc
    have h0 := hM.c0
    have : ((σ0 22).toNat : ℝ) = (σ0 22 : ℝ) := by
      have e := Int.toNat_of_nonneg h0; exact_mod_cast e
    unfold CBp at hC
    calc ((outL P I σ0 g).toFinset.card : ℝ) ≤ ((σ0 22).toNat : ℝ) := by exact_mod_cast hc
      _ = σ0 22 := this
      _ ≤ _ := hC
end MM
end RecGaussColoring.Main.B2R


