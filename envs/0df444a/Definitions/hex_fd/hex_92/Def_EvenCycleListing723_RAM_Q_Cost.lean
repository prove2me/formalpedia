-- Prove2me | Definitions.hex_fd.hex_92.Def_EvenCycleListing723_RAM_Q_Cost
-- name    : EvenCycleListing723_RAM_Q_Cost
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T08:30:27.666477+00:00
-- url     : https://prove2.me/theorems/fd92e93a-db7a-444f-a28b-45291a85d140
-- title:
--   The running-time bound of the light program
-- statement:
--   The light-language step count is at most $C_k(1+n^2+t_{2k}(G)+W_k(G))\,\ell(n)^{q_k}$.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_96.hex_51.Def_EvenCycleListing723_RAM_Q_Main

set_option autoImplicit false

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

/-! ## Rounds: roots are alive, at most `n` rounds -/

theorem cost_roundsFrom_mem {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (f : ℕ) (A : Finset (Fin n)) (p : Finset (Fin n) × Fin n), p ∈ roundsFrom G f A → p.2 ∈ p.1
  | 0, A, p, h => by simp [roundsFrom] at h
  | f + 1, A, p, h => by
    rw [roundsFrom_succ] at h
    split_ifs at h with hr
    · rcases List.mem_cons.1 h with rfl | h
      · exact rootVal_lt G A hr
      · exact cost_roundsFrom_mem G f _ p h
    · simp at h

theorem cost_roundsFrom_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (f : ℕ) (A : Finset (Fin n)), (roundsFrom G f A).length ≤ f
  | 0, A => by simp [roundsFrom]
  | f + 1, A => by
    rw [roundsFrom_succ]
    split_ifs with hr
    · rw [List.length_cons]
      have := cost_roundsFrom_length G f (A.erase ⟨rootVal G A, hr⟩)
      omega
    · simp

theorem cost_rounds_mem {n : ℕ} (G : SimpleGraph (Fin n)) (p : Finset (Fin n) × Fin n)
    (h : p ∈ rounds G) : p.2 ∈ p.1 := by
  rw [T_roundsEq_ok G] at h
  exact cost_roundsFrom_mem G n _ p h

theorem cost_rounds_length {n : ℕ} (G : SimpleGraph (Fin n)) : (rounds G).length ≤ n := by
  rw [T_roundsEq_ok G]
  exact cost_roundsFrom_length G n _

/-! ## List sums -/

theorem cost_list_bound {α : Type} (l : List α) (f g h : α → ℕ) (C a : ℕ)
    (hf : ∀ p ∈ l, f p ≤ C * (a + g p + h p)) :
    (l.map f).sum ≤ C * (l.length * a + (l.map g).sum + (l.map h).sum) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hf p (by simp)
    have h2 := ih (fun q hq => hf q (by simp [hq]))
    calc f p + (l.map f).sum ≤ C * (a + g p + h p) + C * (l.length * a + (l.map g).sum + (l.map h).sum) :=
          Nat.add_le_add h1 h2
      _ = C * ((l.length + 1) * a + (g p + (l.map g).sum) + (h p + (l.map h).sum)) := by ring

theorem cost_card_list_sum {α β : Type} (l : List α) (f : α → Multiset β) :
    Multiset.card (l.map f).sum = (l.map fun p => Multiset.card (f p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

/-! ## Per-round bounds -/

section round
variable (c : Ctx) (G : SimpleGraph (Fin c.n))

theorem cost_dfs (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n) (ci : ℕ) (x : Fin c.n)
    (hci : ci < NFof c.kk c.n) :
    dfsCost c G F A u ci x ≤
      K * (sC c.kk + 2) * (c.kk + 3) * (sC c.kk + 2) * (NFof c.kk c.n + 1) *
        (compsFrom G c.kk F ci A u x).card + K := by
  unfold dfsCost
  have h1 : ci + c.kk + 3 ≤ (c.kk + 3) * (NFof c.kk c.n + 1) := by nlinarith
  have h2 : sC c.kk + 2 - layv G c.kk F ci A u x ≤ sC c.kk + 2 := Nat.sub_le _ _
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left (K * (sC c.kk + 2)) h1) h2
  have h4 := Nat.mul_le_mul_right (compsFrom G c.kk F ci A u x).card h3
  calc _ ≤ K * (sC c.kk + 2) * ((c.kk + 3) * (NFof c.kk c.n + 1)) * (sC c.kk + 2) *
        (compsFrom G c.kk F ci A u x).card + K := Nat.add_le_add_right h4 _
    _ = _ := by ring

theorem cost_dfsSum (F : ℕ → ℕ → ℕ) (hF : ∀ ci v, F ci v < sC c.kk) (A : Finset (Fin c.n))
    (u : Fin c.n) (hu : u ∈ A) (ci : ℕ) (hci : ci < NFof c.kk c.n) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin c.n =>
        layv G c.kk F ci A u x = 1 ∧ surv G c.kk F ci A u x), dfsCost c G F A u ci x ≤
      K * (sC c.kk + 2) * (c.kk + 3) * (sC c.kk + 2) * (NFof c.kk c.n + 1) *
        (cycR G c.kk A u).card + K * c.n := by
  obtain ⟨hp1, -, hp3⟩ := T_paths_ok G c.kk F ci A u c.hk hF hu
  set S := Finset.univ.filter (fun x : Fin c.n => layv G c.kk F ci A u x = 1 ∧ surv G c.kk F ci A u x)
    with hS
  set P := K * (sC c.kk + 2) * (c.kk + 3) * (sC c.kk + 2) * (NFof c.kk c.n + 1) with hP
  have hScard : S.card ≤ c.n := by
    calc S.card ≤ (Finset.univ : Finset (Fin c.n)).card := Finset.card_filter_le _ _
      _ = c.n := by simp
  calc ∑ x ∈ S, dfsCost c G F A u ci x ≤ ∑ x ∈ S, (P * (compsFrom G c.kk F ci A u x).card + K) :=
        Finset.sum_le_sum fun x _ => cost_dfs c G F A u ci x hci
    _ = P * ∑ x ∈ S, (compsFrom G c.kk F ci A u x).card + K * S.card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, smul_eq_mul, Nat.mul_comm K]
    _ ≤ P * (cycR G c.kk A u).card + K * c.n := by
        rw [hp3]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hScard)

/-- Constant of one coloring round. -/
def cost_a (kk : ℕ) : ℕ := K * (sC kk + 8) + 200 + K * (sC kk + 2) * (kk + 3) * (sC kk + 2)

theorem cost_oneCol (F : ℕ → ℕ → ℕ) (hF : ∀ ci v, F ci v < sC c.kk) (A : Finset (Fin c.n))
    (u : Fin c.n) (hu : u ∈ A) (ci : ℕ) (hci : ci < NFof c.kk c.n) :
    oneColCost c G F A u ci + 100 ≤
      cost_a c.kk * ((c.n + 1 + Xr G c.kk A u) + (NFof c.kk c.n + 1) * (cycR G c.kk A u).card) := by
  have hd := cost_dfsSum c G F hF A u hu ci hci
  unfold oneColCost
  set W := c.n + 1 + Xr G c.kk A u with hW
  set N1 := NFof c.kk c.n + 1 with hN1
  set R := (cycR G c.kk A u).card with hR
  set s := sC c.kk with hs
  set Q := K * (s + 2) * (c.kk + 3) * (s + 2) with hQ
  generalize (∑ x ∈ Finset.univ.filter (fun x : Fin c.n =>
        layv G c.kk F ci A u x = 1 ∧ surv G c.kk F ci A u x), dfsCost c G F A u ci x) = D at hd ⊢
  have e1 : K * (s + 2) * (c.kk + 3) * (s + 2) * N1 * R = Q * N1 * R := by rw [hQ]
  rw [e1] at hd
  have hW1 : 1 ≤ W := by omega
  have hnW : c.n + 1 ≤ W := by omega
  have k1 : K * (c.n + 1) ≤ K * W := Nat.mul_le_mul_left _ hnW
  have k2 : K * c.n ≤ K * W := Nat.mul_le_mul_left _ (by omega)
  have k3 : K * (s + 8) * 1 ≤ K * (s + 8) * W := Nat.mul_le_mul_left _ hW1
  have k4 : 0 ≤ Q * W := Nat.zero_le _
  have k5 : 0 ≤ (K * (s + 8) + 200) * (N1 * R) := Nat.zero_le _
  unfold cost_a
  rw [← hs, ← hQ]
  nlinarith

/-- Constant of processing one root. -/
def cost_b (kk : ℕ) : ℕ := K * (kk + 2) + 1000 + cost_a kk

theorem cost_process (F : ℕ → ℕ → ℕ) (hF : ∀ ci v, F ci v < sC c.kk) (A : Finset (Fin c.n))
    (u : Fin c.n) (hu : u ∈ A) :
    processCost c G F A u ≤ cost_b c.kk * (NFof c.kk c.n + 1) * (NFof c.kk c.n + 1) *
      ((c.n + 1 + Xr G c.kk A u) + (cycR G c.kk A u).card) := by
  unfold processCost
  set W := c.n + 1 + Xr G c.kk A u with hW
  set NF := NFof c.kk c.n with hNF
  set R := (cycR G c.kk A u).card with hR
  set a := cost_a c.kk with ha
  have hsum : ∑ ci ∈ Finset.range NF, (oneColCost c G F A u ci + 100) ≤ NF * (a * (W + (NF + 1) * R)) := by
    calc ∑ ci ∈ Finset.range NF, (oneColCost c G F A u ci + 100) ≤
          ∑ ci ∈ Finset.range NF, a * (W + (NF + 1) * R) :=
          Finset.sum_le_sum fun ci hci => cost_oneCol c G F hF A u hu ci (Finset.mem_range.1 hci)
      _ = NF * (a * (W + (NF + 1) * R)) := by simp
  generalize ∑ ci ∈ Finset.range NF, (oneColCost c G F A u ci + 100) = S at hsum ⊢
  unfold cost_b
  rw [← ha]
  set N1 := NF + 1 with hN1
  have hW1 : 1 ≤ W := by omega
  have hnW : c.n + 1 ≤ W := by omega
  have hN11 : 1 ≤ N1 := by omega
  have hNN : NF ≤ N1 := by omega
  -- bound S
  have hS : S ≤ a * N1 * W + a * (N1 * N1) * R := by
    calc S ≤ NF * (a * (W + N1 * R)) := hsum
      _ ≤ N1 * (a * (W + N1 * R)) := Nat.mul_le_mul_right _ hNN
      _ = a * N1 * W + a * (N1 * N1) * R := by ring
  have hNN2 : N1 ≤ N1 * N1 := Nat.le_mul_of_pos_left _ hN11
  have hNN2' : 1 ≤ N1 * N1 := by nlinarith
  have m1 : a * N1 * W ≤ a * (N1 * N1) * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNN2)
  have m2 : (K * (c.kk + 2) + 1000) * W ≤ (K * (c.kk + 2) + 1000) * (N1 * N1) * W := by
    calc (K * (c.kk + 2) + 1000) * W = (K * (c.kk + 2) + 1000) * 1 * W := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNN2')
  have m3 : K * (c.kk + 1) * W + K * (c.n + 1) + 1000 ≤ (K * (c.kk + 2) + 1000) * W := by
    have : K * (c.n + 1) ≤ K * W := Nat.mul_le_mul_left _ hnW
    nlinarith
  have m4 : 0 ≤ (K * (c.kk + 2) + 1000) * (N1 * N1) * R := Nat.zero_le _
  calc K * (c.kk + 1) * W + K * (c.n + 1) + S + 1000
      ≤ (K * (c.kk + 2) + 1000) * (N1 * N1) * W + a * (N1 * N1) * W + a * (N1 * N1) * R +
          (K * (c.kk + 2) + 1000) * (N1 * N1) * R := by omega
    _ = (K * (c.kk + 2) + 1000 + a) * N1 * N1 * (W + R) := by ring

/-- Constant of one round including the loop overhead. -/
def cost_g (kk : ℕ) : ℕ := cost_b kk + 2 * K + 1000

theorem cost_roundStep (F : ℕ → ℕ → ℕ) (hF : ∀ ci v, F ci v < sC c.kk) (A : Finset (Fin c.n))
    (u : Fin c.n) (hu : u ∈ A) :
    processCost c G F A u + 2 * K * (c.n + 1) + 1000 ≤
      cost_g c.kk * (NFof c.kk c.n + 1) * (NFof c.kk c.n + 1) *
        ((c.n + 1) + Xr G c.kk A u + (cycR G c.kk A u).card) := by
  have hp := cost_process c G F hF A u hu
  set W := c.n + 1 + Xr G c.kk A u with hW
  set N1 := NFof c.kk c.n + 1 with hN1
  set R := (cycR G c.kk A u).card with hR
  have e : c.n + 1 + Xr G c.kk A u + R = W + R := rfl
  rw [e]
  have hN11 : 1 ≤ N1 * N1 := by
    have : 1 ≤ N1 := by omega
    nlinarith
  have hWR : c.n + 1 ≤ N1 * N1 * (W + R) := by
    calc c.n + 1 ≤ 1 * (W + R) := by omega
      _ ≤ N1 * N1 * (W + R) := Nat.mul_le_mul_right _ hN11
  have hWR1 : 1 ≤ N1 * N1 * (W + R) := by omega
  have m1 : 2 * K * (c.n + 1) ≤ 2 * K * (N1 * N1 * (W + R)) := Nat.mul_le_mul_left _ hWR
  have m2 : 1000 * 1 ≤ 1000 * (N1 * N1 * (W + R)) := Nat.mul_le_mul_left _ hWR1
  calc processCost c G F A u + 2 * K * (c.n + 1) + 1000
      ≤ cost_b c.kk * N1 * N1 * (W + R) + 2 * K * (N1 * N1 * (W + R)) + 1000 * (N1 * N1 * (W + R)) := by
        omega
    _ = cost_g c.kk * N1 * N1 * (W + R) := by unfold cost_g; ring

theorem cost_rounds (F : ℕ → ℕ → ℕ) (hF : ∀ ci v, F ci v < sC c.kk) :
    roundsCost c G F ≤
      cost_g c.kk * (NFof c.kk c.n + 1) * (NFof c.kk c.n + 1) *
        (c.n * (c.n + 1) + exploration G c.kk + cycleCount G c.kk) + K * (c.n + 1) + 1000 := by
  unfold roundsCost
  have hb := cost_list_bound (rounds G)
    (fun au => processCost c G F au.1 au.2 + 2 * K * (c.n + 1) + 1000)
    (fun au => Xr G c.kk au.1 au.2) (fun au => (cycR G c.kk au.1 au.2).card)
    (cost_g c.kk * (NFof c.kk c.n + 1) * (NFof c.kk c.n + 1)) (c.n + 1)
    (fun p hp => cost_roundStep c G F hF p.1 p.2 (cost_rounds_mem G p hp))
  have hX : ((rounds G).map fun au => Xr G c.kk au.1 au.2).sum = exploration G c.kk := rfl
  have hT : ((rounds G).map fun au => (cycR G c.kk au.1 au.2).card).sum = cycleCount G c.kk := by
    rw [← (T_count_ok G c.kk c.hk).1]
    have := congrArg Multiset.card (T_partition_ok G c.kk c.hk)
    rw [cost_card_list_sum] at this
    simpa using this
  rw [hX, hT] at hb
  have hl : (rounds G).length * (c.n + 1) ≤ c.n * (c.n + 1) :=
    Nat.mul_le_mul_right _ (cost_rounds_length G)
  have hb2 := Nat.mul_le_mul_left (cost_g c.kk * (NFof c.kk c.n + 1) * (NFof c.kk c.n + 1))
    (Nat.add_le_add_right (Nat.add_le_add_right hl (exploration G c.kk)) (cycleCount G c.kk))
  omega

end round

/-! ## Logarithmic factors -/

theorem cost_ls_pos (n : ℕ) : 1 ≤ logarithmicSize n := by
  unfold logarithmicSize; omega

theorem cost_L_le (n : ℕ) : Lof n ≤ logarithmicSize n := by
  unfold Lof logarithmicSize
  rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.log2_eq_log_two]
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (max 2 n)
  rw [Nat.succ_eq_add_one] at h
  have : n ≤ max 2 n := le_max_right _ _
  rw [Nat.add_comm 1]
  omega

theorem cost_nDig_ge (kk : ℕ) : sC kk - 1 ≤ nDig kk ∧ 1 ≤ nDig kk := by
  unfold nDig
  have := Nat.one_le_two_pow (n := sC kk - 1)
  omega

theorem cost_NF_le (kk n : ℕ) :
    NFof kk n + 1 ≤ (sC kk ^ (2 ^ (sC kk - 1)) + 1) * logarithmicSize n ^ nDig kk := by
  unfold NFof
  have hl := cost_ls_pos n
  have h1 : Lof n ^ (sC kk - 1) ≤ logarithmicSize n ^ (sC kk - 1) :=
    Nat.pow_le_pow_left (cost_L_le n) _
  have h2 : logarithmicSize n ^ (sC kk - 1) ≤ logarithmicSize n ^ nDig kk :=
    Nat.pow_le_pow_right hl (cost_nDig_ge kk).1
  have h3 : 1 ≤ logarithmicSize n ^ nDig kk := Nat.one_le_pow _ _ hl
  have h4 := Nat.mul_le_mul_right (sC kk ^ (2 ^ (sC kk - 1))) (h1.trans h2)
  nlinarith

theorem cost_blk1_le (kk n : ℕ) :
    blk1 kk (Lof n) 0 ≤ (sC kk + 2) ^ nDig kk * logarithmicSize n ^ nDig kk := by
  unfold blk1
  rw [← mul_pow]
  have hl := cost_ls_pos n
  have hL := cost_L_le n
  calc ∏ i ∈ Finset.Ico 0 (nDig kk), (base kk (Lof n) i + 1)
      ≤ ((sC kk + 2) * logarithmicSize n) ^ (Finset.Ico 0 (nDig kk)).card := by
        apply Finset.prod_le_pow_card
        intro i _
        unfold base
        split_ifs <;> nlinarith
    _ = _ := by simp

/-! ## The main bound -/

theorem cost_sq_aux (n : ℕ) : (n + 1) * (n + 1) ≤ 2 * (n * n) + 2 := by
  rcases n with _ | m
  · norm_num
  · nlinarith

/-- The constant. -/
def cost_CC (kk : ℕ) : ℕ :=
  2 * K * (nDig kk + 2) + 6 * K + 2 * K * (sC kk + 2) * (nDig kk + 2) * (sC kk + 2) ^ nDig kk +
    2 * K + 2 * cost_g kk * (sC kk ^ (2 ^ (sC kk - 1)) + 1) * (sC kk ^ (2 ^ (sC kk - 1)) + 1) +
    2 * K + 1000 + 1024 + 2 * K

theorem mainCost_le (kk : ℕ) (hk : 2 ≤ kk) : ∃ CC qq : ℕ, ∀ (c : Ctx) (G : SimpleGraph (Fin c.n)), c.kk = kk →
    mainCost c G ≤ CC * (1 + c.n ^ 2 + cycleCount G kk + exploration G kk) * logarithmicSize c.n ^ qq := by
  refine ⟨cost_CC kk, 2 * nDig kk, ?_⟩
  intro c G hck
  subst hck
  have hR := cost_rounds c G (famF c.kk (Lof c.n)) (T_family_ok c.n c.kk c.hk).2.1
  have hNF := cost_NF_le c.kk c.n
  have hblk := cost_blk1_le c.kk c.n
  have hL := cost_L_le c.n
  have hl := cost_ls_pos c.n
  unfold mainCost
  generalize roundsCost c G (famF c.kk (Lof c.n)) = RC at hR ⊢
  set D := nDig c.kk with hD
  set s := sC c.kk with hs
  set S := s ^ (2 ^ (s - 1)) with hS
  set ℓ := logarithmicSize c.n with hℓ
  set T := cycleCount G c.kk with hT
  set X := exploration G c.kk with hX
  set L := Lof c.n with hLd
  set γ := cost_g c.kk with hγ
  set N1 := NFof c.kk c.n + 1 with hN1
  set B := blk1 c.kk L 0 with hB
  set M := 1 + c.n ^ 2 + T + X with hM
  have hQ : ℓ ^ (2 * D) = ℓ ^ D * ℓ ^ D := by rw [two_mul, pow_add]
  rw [hQ]
  set Q := ℓ ^ D with hQd
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hl
  have hℓQ : ℓ ≤ Q := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ D := Nat.pow_le_pow_right hl (cost_nDig_ge c.kk).2
  have hn2 : c.n ^ 2 = c.n * c.n := sq c.n
  have hsq := cost_sq_aux c.n
  have hnn := Nat.le_mul_self c.n
  have hM' : M = 1 + c.n * c.n + T + X := by rw [hM, hn2]
  have hM1 : 1 ≤ M := by omega
  have hnM : c.n + 1 ≤ 2 * M := by rw [hM']; omega
  have hnnM : (c.n + 1) * (c.n + 1) ≤ 2 * M := by rw [hM']; omega
  have hnnM' : c.n * (c.n + 1) + X + T ≤ 2 * M := by
    rw [hM', Nat.mul_succ]; omega
  set Z := M * (Q * Q) with hZ
  have hQQ : 1 ≤ Q * Q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hMZ : M ≤ Z := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * (Q * Q) := Nat.mul_le_mul_left _ hQQ
  have hMQZ : M * Q ≤ Z := by
    calc M * Q = M * (Q * 1) := by ring
      _ ≤ M * (Q * Q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ1)
  have hZ1 : 1 ≤ Z := le_trans hM1 hMZ
  -- term 1
  have t1 : K * (c.n + D + 2) ≤ 2 * K * (D + 2) * Z := by
    have : c.n + D + 2 ≤ (D + 2) * (2 * M) := by nlinarith
    calc K * (c.n + D + 2) ≤ K * ((D + 2) * (2 * M)) := Nat.mul_le_mul_left _ this
      _ = 2 * K * (D + 2) * M := by ring
      _ ≤ 2 * K * (D + 2) * Z := Nat.mul_le_mul_left _ hMZ
  -- term 2
  have t2 : K * (c.n + 1) * (L + 2) ≤ 6 * K * Z := by
    have hL2 : L + 2 ≤ 3 * Q := by omega
    calc K * (c.n + 1) * (L + 2) ≤ K * (2 * M) * (3 * Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hnM) hL2
      _ = 6 * K * (M * Q) := by ring
      _ ≤ 6 * K * Z := Nat.mul_le_mul_left _ hMQZ
  -- term 3
  have t3 : K * (c.n + 1) * (s + 2) * (D + 2) * B ≤ 2 * K * (s + 2) * (D + 2) * (s + 2) ^ D * Z := by
    calc K * (c.n + 1) * (s + 2) * (D + 2) * B ≤ K * (2 * M) * (s + 2) * (D + 2) * ((s + 2) ^ D * Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ hnM))) hblk
      _ = 2 * K * (s + 2) * (D + 2) * (s + 2) ^ D * (M * Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hMQZ
  -- term 4
  have t4 : K * (c.n + 1) * (c.n + 1) ≤ 2 * K * Z := by
    calc K * (c.n + 1) * (c.n + 1) = K * ((c.n + 1) * (c.n + 1)) := by ring
      _ ≤ K * (2 * M) := Nat.mul_le_mul_left _ hnnM
      _ = 2 * K * M := by ring
      _ ≤ 2 * K * Z := Nat.mul_le_mul_left _ hMZ
  -- term 5 (rounds)
  have t5 : RC ≤ 2 * γ * (S + 1) * (S + 1) * Z + 2 * K * Z + 1000 * Z := by
    have hNN : N1 * N1 ≤ (S + 1) * (S + 1) * (Q * Q) := by
      calc N1 * N1 ≤ ((S + 1) * Q) * ((S + 1) * Q) := Nat.mul_le_mul hNF hNF
        _ = _ := by ring
    have a1 : γ * N1 * N1 * (c.n * (c.n + 1) + X + T) ≤ 2 * γ * (S + 1) * (S + 1) * Z := by
      calc γ * N1 * N1 * (c.n * (c.n + 1) + X + T) = γ * (N1 * N1) * (c.n * (c.n + 1) + X + T) := by ring
        _ ≤ γ * ((S + 1) * (S + 1) * (Q * Q)) * (2 * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hNN) hnnM'
        _ = 2 * γ * (S + 1) * (S + 1) * Z := by rw [hZ]; ring
    have a2 : K * (c.n + 1) ≤ 2 * K * Z := by
      calc K * (c.n + 1) ≤ K * (2 * M) := Nat.mul_le_mul_left _ hnM
        _ = 2 * K * M := by ring
        _ ≤ 2 * K * Z := Nat.mul_le_mul_left _ hMZ
    have a3 : 1000 * 1 ≤ 1000 * Z := Nat.mul_le_mul_left _ hZ1
    omega
  have t6 : (1024 + 2 * K) * 1 ≤ (1024 + 2 * K) * Z := Nat.mul_le_mul_left _ hZ1
  have hfin : cost_CC c.kk * M * (Q * Q) =
      2 * K * (D + 2) * Z + 6 * K * Z + 2 * K * (s + 2) * (D + 2) * (s + 2) ^ D * Z + 2 * K * Z +
        (2 * γ * (S + 1) * (S + 1) * Z + 2 * K * Z + 1000 * Z) + (1024 + 2 * K) * Z := by
    rw [hZ]; unfold cost_CC; ring
  rw [hfin]
  omega

end ECL


