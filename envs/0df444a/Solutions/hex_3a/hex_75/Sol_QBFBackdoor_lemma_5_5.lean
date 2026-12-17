-- Prove2me | solution 1 for QBFBackdoor.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T07:05:32.346521+00:00
-- url     : https://prove2.me/submissions/c4dced1a-985f-4ecc-902a-4c2c821521c5

import Mathlib
import Definitions.hex_0d.hex_26.Def_QBFBackdoor_DQBF

namespace QBFBackdoor
set_option autoImplicit false

variable {n : ℕ}

lemma pHF_step (q : Fin n → Bool) (F : (Fin n → Bool) → Prop) (k : ℕ) (h : k < n)
    (x : Fin n → Bool) :
    prefixHoldsFrom q F k x =
      (if q ⟨k, h⟩ then ∃ b : Bool, prefixHoldsFrom q F (k + 1) (Function.update x ⟨k, h⟩ b)
       else ∀ b : Bool, prefixHoldsFrom q F (k + 1) (Function.update x ⟨k, h⟩ b)) := by
  rw [prefixHoldsFrom]; simp [h]

lemma pHF_done (q : Fin n → Bool) (F : (Fin n → Bool) → Prop) (k : ℕ) (h : ¬ k < n)
    (x : Fin n → Bool) : prefixHoldsFrom q F k x = F x := by
  rw [prefixHoldsFrom]; simp [h]

/-- A block of trailing existential quantifiers is one existential over the tail. -/
lemma pHF_tail_exists (q : Fin n → Bool) (F : (Fin n → Bool) → Prop) :
    ∀ (d k : ℕ), n - k ≤ d → (∀ i : Fin n, k ≤ (i : ℕ) → q i = true) →
      ∀ x : Fin n → Bool,
        (prefixHoldsFrom q F k x ↔
          ∃ x' : Fin n → Bool, (∀ i : Fin n, (i : ℕ) < k → x' i = x i) ∧ F x') := by
  intro d
  induction d with
  | zero =>
      intro k hk _ x
      have hnk : ¬ k < n := by omega
      rw [pHF_done q F k hnk x]
      constructor
      · intro hF; exact ⟨x, fun _ _ => rfl, hF⟩
      · rintro ⟨x', hag, hF⟩
        have : x' = x := funext fun i => hag i (by omega)
        rwa [this] at hF
  | succ d ih =>
      intro k hk hq x
      by_cases h : k < n
      · rw [pHF_step q F k h x, if_pos (hq ⟨k, h⟩ (le_refl k))]
        constructor
        · rintro ⟨b, hb⟩
          rw [ih (k+1) (by omega) (fun i hi => hq i (by omega))] at hb
          obtain ⟨x', hag, hF⟩ := hb
          refine ⟨x', fun i hi => ?_, hF⟩
          rw [hag i (by omega), Function.update_of_ne]
          exact fun hc => by rw [hc] at hi; exact absurd hi (by simp)
        · rintro ⟨x', hag, hF⟩
          refine ⟨x' ⟨k, h⟩, ?_⟩
          rw [ih (k+1) (by omega) (fun i hi => hq i (by omega))]
          refine ⟨x', fun i hi => ?_, hF⟩
          rcases eq_or_ne i ⟨k, h⟩ with rfl | hne
          · simp
          · rw [Function.update_of_ne hne]
            exact hag i (by
              have : (i : ℕ) ≠ k := fun hc => hne (Fin.ext hc)
              omega)
      · rw [pHF_done q F k h x]
        constructor
        · intro hF; exact ⟨x, fun _ _ => rfl, hF⟩
        · rintro ⟨x', hag, hF⟩
          have : x' = x := funext fun i => hag i (by omega)
          rwa [this] at hF

lemma append_true_of_ge {N : ℕ} (q : Fin n → Bool) (i : Fin (n + N)) (hi : n ≤ (i : ℕ)) :
    Fin.append q (fun _ => true) i = true := by
  have h : i = Fin.natAdd n ⟨(i : ℕ) - n, by omega⟩ := Fin.ext (by simp; omega)
  rw [h, Fin.append_right]

lemma append_eq_of_agree {N : ℕ} (x x' : Fin (n + N) → Bool)
    (hag : ∀ i : Fin (n + N), (i : ℕ) < n → x' i = x i) :
    Fin.append (fun i => x (Fin.castAdd N i)) (fun j => x' (Fin.natAdd n j)) = x' := by
  funext i
  rcases lt_or_ge (i : ℕ) n with hi | hi
  · have h : i = Fin.castAdd N ⟨(i : ℕ), hi⟩ := Fin.ext rfl
    rw [h, Fin.append_left]
    exact (hag _ (by simpa using hi)).symm
  · have h : i = Fin.natAdd n ⟨(i : ℕ) - n, by omega⟩ := Fin.ext (by simp; omega)
    rw [h, Fin.append_right]

/-- Splitting a prefix `q` followed by `N` existentials. -/
lemma pHF_append_split {N : ℕ} (q : Fin n → Bool) (F : (Fin (n + N) → Bool) → Prop) :
    ∀ (d k : ℕ), n - k ≤ d → k ≤ n → ∀ x : Fin (n + N) → Bool,
      (prefixHoldsFrom (Fin.append q (fun _ => true)) F k x ↔
        prefixHoldsFrom q (fun α => ∃ y : Fin N → Bool, F (Fin.append α y)) k
          (fun i => x (Fin.castAdd N i))) := by
  intro d
  induction d with
  | zero =>
      intro k hd hk x
      have hkn : k = n := by omega
      subst hkn
      rw [pHF_done q _ k (by omega), pHF_tail_exists (Fin.append q (fun _ => true)) F
        N k (by omega) (fun i hi => append_true_of_ge q i (by omega)) x]
      constructor
      · rintro ⟨x', hag, hF⟩
        exact ⟨fun j => x' (Fin.natAdd k j), by rwa [append_eq_of_agree x x' hag]⟩
      · rintro ⟨y, hF⟩
        refine ⟨Fin.append (fun i => x (Fin.castAdd N i)) y, fun i hi => ?_, hF⟩
        have h : i = Fin.castAdd N ⟨(i : ℕ), hi⟩ := Fin.ext rfl
        rw [h, Fin.append_left]
  | succ d ih =>
      intro k hd hk x
      by_cases h : k < n
      · have hfin : (⟨k, by omega⟩ : Fin (n + N)) = Fin.castAdd N ⟨k, h⟩ := Fin.ext rfl
        have hq : (Fin.append q (fun _ => true) : Fin (n + N) → Bool)
            (⟨k, by omega⟩ : Fin (n + N)) = q ⟨k, h⟩ := by
          rw [hfin, Fin.append_left]
        rw [pHF_step (Fin.append q (fun _ => true)) F k (by omega) x, pHF_step q _ k h _, hq]
        have hupd : ∀ b : Bool,
            (fun i => (Function.update x (⟨k, by omega⟩ : Fin (n + N)) b) (Fin.castAdd N i))
              = Function.update (fun i => x (Fin.castAdd N i)) ⟨k, h⟩ b := by
          intro b; funext i
          rcases eq_or_ne i (⟨k, h⟩ : Fin n) with rfl | hne
          · rw [hfin.symm]; simp
          · rw [Function.update_of_ne hne, Function.update_of_ne]
            exact fun hc => hne (Fin.ext (by simpa using congrArg Fin.val hc))
        cases hqk : q ⟨k, h⟩ <;> simp only [hqk, if_true, if_false, Bool.false_eq_true]
        · exact forall_congr' fun b => by
            rw [← hupd b]; exact ih (k+1) (by omega) (by omega) _
        · exact exists_congr fun b => by
            rw [← hupd b]; exact ih (k+1) (by omega) (by omega) _
      · have hkn : k = n := by omega
        subst hkn
        rw [pHF_done q _ k (by omega), pHF_tail_exists (Fin.append q (fun _ => true)) F
          N k (by omega) (fun i hi => append_true_of_ge q i (by omega)) x]
        constructor
        · rintro ⟨x', hag, hF⟩
          exact ⟨fun j => x' (Fin.natAdd k j), by rwa [append_eq_of_agree x x' hag]⟩
        · rintro ⟨y, hF⟩
          refine ⟨Fin.append (fun i => x (Fin.castAdd N i)) y, fun i hi => ?_, hF⟩
          have h2 : i = Fin.castAdd N ⟨(i : ℕ), hi⟩ := Fin.ext rfl
          rw [h2, Fin.append_left]

/-- `Q∃Y. F` is `Q. (∃Y. F)`. -/
lemma prefixHolds_append_true {N : ℕ} (q : Fin n → Bool) (F : (Fin (n + N) → Bool) → Prop) :
    PrefixHolds (Fin.append q (fun _ => true)) F ↔
      PrefixHolds q (fun α => ∃ y : Fin N → Bool, F (Fin.append α y)) := by
  unfold PrefixHolds
  exact pHF_append_split q F n 0 (by omega) (by omega) _

/-- The variable an atom constrains first. -/
def fstVar : ∀ {n : ℕ}, GAtom n → Fin n
  | _, .unit x _ => x
  | _, .eq x _ => x

/-- The value `fstVar A` is forced to take. -/
def tgt : ∀ {n : ℕ}, GAtom n → (Fin n → Bool) → Bool
  | _, .unit _ b, _ => b
  | _, .eq _ z, α => α z

lemma sat_iff_fstVar {n : ℕ} (A : GAtom n) (α : Fin n → Bool) :
    A.Sat α ↔ α (fstVar A) = tgt A α := by
  cases A <;> simp [GAtom.Sat, fstVar, tgt]

/-- The `k`-th share variable of atom `i`, as a variable of `Fin (n + m*(r-1))`. -/
def yv {n : ℕ} (m r : ℕ) (hr : 2 ≤ r) (i : Fin m) (k : ℕ) : Fin (n + m * (r - 1)) :=
  Fin.natAdd n (finProdFinEquiv (i, ⟨min k (r - 2), lt_of_le_of_lt (Nat.min_le_right _ _)
    (by omega)⟩))

/-- Part `j`'s share of atom `A` (atom index `i`). -/
def share {n : ℕ} (m r : ℕ) (hr : 2 ≤ r) (j : Fin r) (i : Fin m) (A : GAtom n) :
    GAtom (n + m * (r - 1)) :=
  if (j : ℕ) = 0 then GAtom.eq (Fin.castAdd _ (fstVar A)) (yv m r hr i 0)
  else if (j : ℕ) = r - 1 then
    (match A with
     | .unit _ b => GAtom.unit (yv m r hr i (r - 2)) b
     | .eq _ z => GAtom.eq (yv m r hr i (r - 2)) (Fin.castAdd _ z))
  else GAtom.eq (yv m r hr i ((j : ℕ) - 1)) (yv m r hr i (j : ℕ))

/-- The share values read off an assignment to the fresh block. -/
def vv {m r : ℕ} (hr : 2 ≤ r) (y : Fin (m * (r - 1)) → Bool) (i : Fin m) (k : ℕ) : Bool :=
  y (finProdFinEquiv (i, ⟨min k (r - 2), lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩))

lemma yv_append {n m r : ℕ} (hr : 2 ≤ r) (i : Fin m) (k : ℕ)
    (α : Fin n → Bool) (y : Fin (m * (r - 1)) → Bool) :
    Fin.append α y (yv m r hr i k) = vv hr y i k := by
  simp [yv, vv, Fin.append_right]

lemma share_sat {n m r : ℕ} (hr : 2 ≤ r) (j : Fin r) (i : Fin m) (A : GAtom n)
    (α : Fin n → Bool) (y : Fin (m * (r - 1)) → Bool) :
    (share m r hr j i A).Sat (Fin.append α y) ↔
      (if (j : ℕ) = 0 then α (fstVar A) = vv hr y i 0
       else if (j : ℕ) = r - 1 then vv hr y i (r - 2) = tgt A α
       else vv hr y i ((j : ℕ) - 1) = vv hr y i (j : ℕ)) := by
  unfold share
  split_ifs with h0 h1
  · cases A <;> simp [GAtom.Sat, fstVar, Fin.append_left, yv_append hr i 0 α y]
  · cases A <;> simp [GAtom.Sat, tgt, Fin.append_left, yv_append hr i (r-2) α y]
  · simp [GAtom.Sat, yv_append hr i _ α y]

lemma satAll_map_finRange {M m : ℕ} (f : Fin m → GAtom M) (x : Fin M → Bool) :
    SatAll ((List.finRange m).map f) x ↔ ∀ i, (f i).Sat x := by
  simp [SatAll]

lemma satAll_get {M : ℕ} (ψ : List (GAtom M)) (x : Fin M → Bool) :
    SatAll ψ x ↔ ∀ i : Fin ψ.length, (ψ.get i).Sat x := by
  constructor
  · intro h i; exact h _ (List.get_mem _ _)
  · intro h C hC
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
    exact h i

/-- The middle parts chain the shares together. -/
lemma vv_chain {m r : ℕ} (hr : 2 ≤ r) (y : Fin (m * (r - 1)) → Bool) (i : Fin m)
    (hmid : ∀ t : ℕ, 0 < t → t < r - 1 → vv hr y i (t - 1) = vv hr y i t) :
    ∀ t : ℕ, t ≤ r - 2 → vv hr y i 0 = vv hr y i t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      have h1 : vv hr y i t = vv hr y i (t + 1) := by
        have := hmid (t + 1) (by omega) (by omega)
        simpa using this
      rw [← h1]; exact ih (by omega)

/-- The assignment to the fresh block used as a witness: share `s` of atom `i` takes the value
`α (fstVar A_i)` when `s < c` and the target value `tgt A_i α` otherwise. -/
def wit {n m : ℕ} (r : ℕ) (ψ : Fin m → GAtom n) (α : Fin n → Bool) (c : ℕ) :
    Fin (m * (r - 1)) → Bool :=
  fun k => if ((finProdFinEquiv.symm k).2 : ℕ) < c
           then α (fstVar (ψ (finProdFinEquiv.symm k).1))
           else tgt (ψ (finProdFinEquiv.symm k).1) α

lemma vv_wit {n m r : ℕ} (hr : 2 ≤ r) (ψ : Fin m → GAtom n) (α : Fin n → Bool) (c : ℕ)
    (i : Fin m) (k : ℕ) :
    vv hr (wit r ψ α c) i k =
      if min k (r - 2) < c then α (fstVar (ψ i)) else tgt (ψ i) α := by
  simp [vv, wit]

/-- The `r` parts of `ϕ`. -/
def parts5 {n : ℕ} (ϕ : List (GAtom n)) (r : ℕ) (hr : 2 ≤ r) (j : Fin r) :
    List (GAtom (n + ϕ.length * (r - 1))) :=
  (List.finRange ϕ.length).map (fun i => share ϕ.length r hr j i (ϕ.get i))

lemma parts5_length {n : ℕ} (ϕ : List (GAtom n)) (r : ℕ) (hr : 2 ≤ r) (j : Fin r) :
    (parts5 ϕ r hr j).length = ϕ.length := by simp [parts5]

lemma parts5_sat {n : ℕ} (ϕ : List (GAtom n)) (r : ℕ) (hr : 2 ≤ r) (j : Fin r)
    (α : Fin n → Bool) (y : Fin (ϕ.length * (r - 1)) → Bool) :
    SatAll (parts5 ϕ r hr j) (Fin.append α y) ↔
      ∀ i : Fin ϕ.length,
        (if (j : ℕ) = 0 then α (fstVar (ϕ.get i)) = vv hr y i 0
         else if (j : ℕ) = r - 1 then vv hr y i (r - 2) = tgt (ϕ.get i) α
         else vv hr y i ((j : ℕ) - 1) = vv hr y i (j : ℕ)) := by
  rw [parts5, satAll_map_finRange]
  exact forall_congr' fun i => share_sat hr j i (ϕ.get i) α y

/-- Item 2: every proper subcollection of the parts is satisfiable for free. -/
lemma parts5_proper {n : ℕ} (ϕ : List (GAtom n)) (r : ℕ) (hr : 2 ≤ r)
    (T : Finset (Fin r)) (hT : T ≠ Finset.univ) (α : Fin n → Bool) :
    ∃ y : Fin (ϕ.length * (r - 1)) → Bool,
      ∀ j ∈ T, SatAll (parts5 ϕ r hr j) (Fin.append α y) := by
  classical
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin r, j0 ∉ T := by
    by_contra hc
    push_neg at hc
    exact hT (Finset.eq_univ_of_forall hc)
  refine ⟨wit r (fun i => ϕ.get i) α (j0 : ℕ), ?_⟩
  intro j hj
  have hjne : (j : ℕ) ≠ (j0 : ℕ) := fun hc => hj0 (by rwa [show j0 = j from (Fin.ext hc).symm])
  have hjlt : (j : ℕ) < r := j.isLt
  have hj0lt : (j0 : ℕ) < r := j0.isLt
  rw [parts5_sat]
  intro i
  by_cases h0 : (j : ℕ) = 0
  · rw [if_pos h0, vv_wit]
    rw [if_pos (by omega : min 0 (r - 2) < (j0 : ℕ))]
  · rw [if_neg h0]
    by_cases h1 : (j : ℕ) = r - 1
    · rw [if_pos h1, vv_wit, if_neg (by omega : ¬ (min (r - 2) (r - 2) < (j0 : ℕ)))]
    · rw [if_neg h1, vv_wit, vv_wit,
        show min ((j : ℕ) - 1) (r - 2) = (j : ℕ) - 1 by omega,
        show min (j : ℕ) (r - 2) = (j : ℕ) by omega]
      rcases Nat.lt_or_ge (j : ℕ) (j0 : ℕ) with h | h
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]

/-- Item 3: the parts together are equivalent to `ϕ`. -/
lemma parts5_iff {n : ℕ} (ϕ : List (GAtom n)) (r : ℕ) (hr : 2 ≤ r) (α : Fin n → Bool) :
    SatAll ϕ α ↔ ∃ y : Fin (ϕ.length * (r - 1)) → Bool,
      ∀ j, SatAll (parts5 ϕ r hr j) (Fin.append α y) := by
  constructor
  · intro hsat
    refine ⟨wit r (fun i => ϕ.get i) α (r - 1), fun j => ?_⟩
    rw [parts5_sat]
    intro i
    have hlo : ∀ k : ℕ, vv hr (wit r (fun i => ϕ.get i) α (r - 1)) i k
        = α (fstVar (ϕ.get i)) := by
      intro k; rw [vv_wit, if_pos (by omega)]
    by_cases h0 : (j : ℕ) = 0
    · rw [if_pos h0, hlo]
    · rw [if_neg h0]
      by_cases h1 : (j : ℕ) = r - 1
      · rw [if_pos h1, hlo]
        exact (sat_iff_fstVar (ϕ.get i) α).mp (hsat _ (List.get_mem _ _))
      · rw [if_neg h1, hlo, hlo]
  · rintro ⟨y, hy⟩
    rw [satAll_get]
    intro i
    rw [sat_iff_fstVar]
    have h0 : α (fstVar (ϕ.get i)) = vv hr y i 0 := by
      have := (parts5_sat ϕ r hr ⟨0, by omega⟩ α y).mp (hy ⟨0, by omega⟩) i
      simpa using this
    have hlast : vv hr y i (r - 2) = tgt (ϕ.get i) α := by
      have := (parts5_sat ϕ r hr ⟨r - 1, by omega⟩ α y).mp (hy ⟨r - 1, by omega⟩) i
      rw [if_neg (by simp; omega), if_pos (by simp)] at this
      exact this
    have hmid : ∀ t : ℕ, 0 < t → t < r - 1 → vv hr y i (t - 1) = vv hr y i t := by
      intro t ht0 htr
      have := (parts5_sat ϕ r hr ⟨t, by omega⟩ α y).mp (hy ⟨t, by omega⟩) i
      rw [if_neg (by simp; omega), if_neg (by simp; omega)] at this
      simpa using this
    rw [h0, vv_chain hr y i hmid (r - 2) (le_refl _), hlast]

theorem lemma_5_5 {n : ℕ} (ϕ : List (GAtom n)) (r : ℕ) (hr : 2 ≤ r) :
    ∃ (N : ℕ) (parts : Fin r → List (GAtom (n + N))),
      (∀ j, (parts j).length ≤ ϕ.length) ∧
      (∀ T : Finset (Fin r), T ≠ Finset.univ → ∀ α : Fin n → Bool,
        ∃ y : Fin N → Bool, ∀ j ∈ T, SatAll (parts j) (Fin.append α y)) ∧
      (∀ j, ∀ α : Fin n → Bool, ∃ y : Fin N → Bool, SatAll (parts j) (Fin.append α y)) ∧
      (∀ α : Fin n → Bool,
        SatAll ϕ α ↔ ∃ y : Fin N → Bool, ∀ j, SatAll (parts j) (Fin.append α y)) ∧
      (∀ q : Fin n → Bool,
        PrefixHolds q (SatAll ϕ) ↔
          PrefixHolds (Fin.append q (fun _ => true)) (fun x => ∀ j, SatAll (parts j) x)) := by
  classical
  refine ⟨ϕ.length * (r - 1), parts5 ϕ r hr, fun j => (parts5_length ϕ r hr j).le,
    parts5_proper ϕ r hr, ?_, parts5_iff ϕ r hr, ?_⟩
  · intro j α
    have hne : ({j} : Finset (Fin r)) ≠ Finset.univ := by
      intro hc
      have hcard := congrArg Finset.card hc
      simp [Finset.card_univ] at hcard
      omega
    obtain ⟨y, hy⟩ := parts5_proper ϕ r hr {j} hne α
    exact ⟨y, hy j (Finset.mem_singleton_self j)⟩
  · intro q
    rw [prefixHolds_append_true q (fun x => ∀ j, SatAll (parts5 ϕ r hr j) x)]
    have hfun : (fun α : Fin n → Bool => ∃ y : Fin (ϕ.length * (r - 1)) → Bool,
        ∀ j, SatAll (parts5 ϕ r hr j) (Fin.append α y)) = SatAll ϕ :=
      funext fun α => propext (parts5_iff ϕ r hr α).symm
    rw [hfun]

end QBFBackdoor

open QBFBackdoor

theorem solution {n : ℕ} (ϕ : List (GAtom n)) (r : ℕ) (hr : 2 ≤ r) :
    ∃ (N : ℕ) (parts : Fin r → List (GAtom (n + N))),
      (∀ j, (parts j).length ≤ ϕ.length) ∧
      (∀ T : Finset (Fin r), T ≠ Finset.univ → ∀ α : Fin n → Bool,
        ∃ y : Fin N → Bool, ∀ j ∈ T, SatAll (parts j) (Fin.append α y)) ∧
      (∀ j, ∀ α : Fin n → Bool, ∃ y : Fin N → Bool, SatAll (parts j) (Fin.append α y)) ∧
      (∀ α : Fin n → Bool,
        SatAll ϕ α ↔ ∃ y : Fin N → Bool, ∀ j, SatAll (parts j) (Fin.append α y)) ∧
      (∀ q : Fin n → Bool,
        PrefixHolds q (SatAll ϕ) ↔
          PrefixHolds (Fin.append q (fun _ => true)) (fun x => ∀ j, SatAll (parts j) x)) :=
  QBFBackdoor.lemma_5_5 ϕ r hr
