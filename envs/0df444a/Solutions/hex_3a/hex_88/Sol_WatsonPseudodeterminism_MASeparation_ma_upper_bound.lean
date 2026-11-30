-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.ma_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:30:52.230305+00:00
-- url     : https://prove2.me/submissions/5e9ecc46-172c-4acb-9f03-c68ce1b9028c

import Definitions.hex_8d.hex_df.Def_WatsonPseudodeterminism_MASeparation_SeparatingFunction

namespace MAUBAux
open WatsonPseudodeterminism.MASeparation

def sendAll {X Y : Type} : List (X → Bool) → (List Bool → Protocol X Y) → Protocol X Y
  | [], k => k []
  | f :: L, k => .alice f (sendAll L (fun bs => k (false :: bs))) (sendAll L (fun bs => k (true :: bs)))

theorem sendAll_eval {X Y : Type} (L : List (X → Bool)) (k : List Bool → Protocol X Y) (x : X) (y : Y) :
    (sendAll L k).eval x y = (k (L.map (fun f => f x))).eval x y := by
  induction L generalizing k with
  | nil => rfl
  | cons f L ih =>
    simp only [sendAll, Protocol.eval, ih, List.map_cons]
    cases f x <;> simp

theorem sendAll_depth {X Y : Type} (L : List (X → Bool)) (k : List Bool → Protocol X Y) (c : ℕ)
    (hk : ∀ bs, (k bs).depth ≤ c) : (sendAll L k).depth ≤ L.length + c := by
  induction L generalizing k with
  | nil => simpa [sendAll] using hk []
  | cons f L ih =>
    simp only [sendAll, Protocol.depth, List.length_cons]
    have h1 := ih (fun bs => k (false :: bs)) (fun bs => hk _)
    have h2 := ih (fun bs => k (true :: bs)) (fun bs => hk _)
    omega

/-- protocol computing gadget (x i) (y i) -/
def gp {h m : ℕ} (i : Fin m) : Protocol (BlockInput h m) (BlockInput h m) :=
  sendAll (List.ofFn (fun j : Fin h => fun x : BlockInput h m => x i j))
    (fun bs => .bob (fun y => gadget (fun j => bs.getD j.val false) (y i)) (.leaf false) (.leaf true))

theorem gp_eval {h m : ℕ} (i : Fin m) (x y : BlockInput h m) :
    (gp i).eval x y = gadget (x i) (y i) := by
  unfold gp
  rw [sendAll_eval]
  simp only [Protocol.eval]
  have : (fun j : Fin h => ((List.ofFn (fun j : Fin h => fun x : BlockInput h m => x i j)).map
      (fun f => f x)).getD j.val false) = x i := by
    funext j
    simp [List.getD_eq_getElem?_getD]
  rw [this]
  rcases Bool.eq_false_or_eq_true (gadget (x i) (y i)) with hg | hg <;> simp [hg]

theorem gp_depth {h m : ℕ} (i : Fin m) : (gp (h := h) i).depth ≤ h + 1 := by
  unfold gp
  have := sendAll_depth (List.ofFn (fun j : Fin h => fun x : BlockInput h m => x i j))
    (fun bs => .bob (fun y : BlockInput h m => gadget (fun j => bs.getD j.val false) (y i)) (.leaf false) (.leaf true)) 1
    (fun bs => by simp [Protocol.depth])
  simpa using this


theorem acc_pure {X Y : Type} (P : Protocol X Y) (x : X) (y : Y) :
    acceptance (PMF.pure P) x y = if P.eval x y = true then 1 else 0 := by
  unfold acceptance
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases h : P.eval x y = true <;> simp [h]

theorem card_left {n : ℕ} (z : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin (n / 2) => z (Fin.castLE (Nat.div_le_self n 2) i) = true)).card
      = leftWeight z := by
  unfold leftWeight
  apply Finset.card_bij (fun i _ => Fin.castLE (Nat.div_le_self n 2) i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨by simp, hi⟩
  · intro a _ b _ hab
    exact Fin.castLE_injective _ hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hm : z (Fin.castLE (Nat.div_le_self n 2) ⟨b.val, hb.1⟩) = true := hb.2
    exact ⟨⟨b.val, hb.1⟩, by simpa using hm, Fin.ext rfl⟩

theorem acc_unif {h n : ℕ} [NeZero (n / 2)] (x y : BlockInput h n) :
    acceptance ((PMF.uniformOfFintype (Fin (n / 2))).map
        (fun i => gp (h := h) (Fin.castLE (Nat.div_le_self n 2) i))) x y
      = (leftWeight (gadgetPower x y) : ℝ) / ((n / 2 : ℕ) : ℝ) := by
  classical
  unfold acceptance
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, Fintype.card_fin]
  congr 2
  rw [← card_left (gadgetPower x y)]
  rw [Fintype.card_ofFinset]
  congr 1
  ext i
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, gp_eval, gadgetPower]
  exact Iff.rfl


theorem rightWeight_pos {n : ℕ} (z : Fin n → Bool) (h : 0 < rightWeight z) :
    ∃ j : Fin n, n / 2 ≤ j.val ∧ z j = true := by
  unfold rightWeight at h
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj⟩

theorem rightWeight_zero {n : ℕ} (z : Fin n → Bool) (h : rightWeight z = 0) (j : Fin n)
    (hj : n / 2 ≤ j.val) : z j = false := by
  unfold rightWeight at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have := h (Finset.mem_univ j)
  simpa [hj] using this

end MAUBAux

open WatsonPseudodeterminism.MASeparation MAUBAux in
theorem solution :
    ∃ C : ℕ, ∀ n : ℕ, Admissible n → ∃ d : ℕ,
      d ≤ C * (Nat.clog 2 n + 1) ∧ MAProtocol (liftedFn n) d := by
  refine ⟨101, ?_⟩
  rintro n ⟨s, hs, hn⟩
  have hH : n / 2 = 2 * s ^ 2 := by rw [hn]; omega
  have hHpos : 0 < n / 2 := by rw [hH]; positivity
  have : NeZero (n / 2) := ⟨by omega⟩
  have hHreal : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rw [hH, hn]; push_cast; ring
  refine ⟨101 * (Nat.clog 2 n + 1), le_refl _, ?_⟩
  let D0 : RandomProtocol (BlockInput (gadgetLength n) n) (BlockInput (gadgetLength n) n) :=
    (PMF.uniformOfFintype (Fin (n / 2))).map
      (fun i => gp (h := gadgetLength n) (Fin.castLE (Nat.div_le_self n 2) i))
  let Dr : Fin (n / 2) → RandomProtocol (BlockInput (gadgetLength n) n) (BlockInput (gadgetLength n) n) :=
    fun j => PMF.pure (gp (h := gadgetLength n) (⟨n / 2 + j.val, by omega⟩ : Fin n))
  have hdepth : ∀ i : Fin n, (gp (h := gadgetLength n) i).depth ≤ 101 * (Nat.clog 2 n + 1) := by
    intro i
    have := gp_depth (h := gadgetLength n) i
    have h' : gadgetLength n + 1 ≤ 101 * (Nat.clog 2 n + 1) := by unfold gadgetLength; omega
    exact this.trans h'
  refine ⟨n / 2 + 1, Fin.cases D0 Dr, ?_, ?_, ?_, ?_⟩
  · have h1 : n / 2 + 1 ≤ n := by omega
    have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have h3 : 2 ^ Nat.clog 2 n ≤ 2 ^ (101 * (Nat.clog 2 n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro P hP
      simp only [Fin.cases_zero, D0, PMF.support_map, Set.mem_image] at hP
      obtain ⟨a, _, rfl⟩ := hP
      exact hdepth _
    · intro P hP
      simp only [Fin.cases_succ, Dr, PMF.support_pure, Set.mem_singleton_iff] at hP
      rw [hP]; exact hdepth _
  · intro x y hF
    unfold liftedFn outerFn at hF
    split_ifs at hF with h1 h2 <;> try (cases hF; done)
    rcases h1 with hL | hR
    · refine ⟨0, ?_⟩
      simp only [Fin.cases_zero, D0]
      rw [acc_unif, hL, hHreal]
      have : (0 : ℝ) < (n : ℝ) / 2 := by
        have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        linarith
      rw [div_self (ne_of_gt this)]; norm_num
    · obtain ⟨j, hj1, hj2⟩ := rightWeight_pos _ hR
      refine ⟨Fin.succ ⟨j.val - n / 2, by omega⟩, ?_⟩
      simp only [Fin.cases_succ, Dr]
      rw [acc_pure, gp_eval]
      have : (⟨n / 2 + (j.val - n / 2), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rw [this]
      have hj : gadget (x j) (y j) = true := hj2
      simp [hj]; norm_num
  · intro x y hF
    unfold liftedFn outerFn at hF
    split_ifs at hF with h1 h2 <;> try (cases hF; done)
    obtain ⟨hL, hR⟩ := h2
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero, D0]
      rw [acc_unif, hHreal]
      have hpos : (0 : ℝ) < (n : ℝ) / 2 := by
        have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        linarith
      rw [div_le_iff₀ hpos]
      linarith
    · simp only [Fin.cases_succ, Dr]
      rw [acc_pure, gp_eval]
      have := rightWeight_zero _ hR ⟨n / 2 + j.val, by omega⟩ (by simp)
      have hj : gadget (x ⟨n / 2 + j.val, by omega⟩) (y ⟨n / 2 + j.val, by omega⟩) = false := this
      simp [hj]
