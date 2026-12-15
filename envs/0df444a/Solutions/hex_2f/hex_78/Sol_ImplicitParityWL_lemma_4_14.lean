-- Prove2me | solution 1 for ImplicitParityWL.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:23:59.675654+00:00
-- url     : https://prove2.me/submissions/73992e1c-0fcd-4a97-8fb8-eb03190c93dc

import Mathlib
import Definitions.hex_aa.hex_02.Def_ImplicitParityWL_Counter

open ImplicitParityWL

namespace IPWL414
open scoped Classical

noncomputable def S (m : ℕ) (P : ℕ → Prop) : ℕ :=
  ∑ i ∈ Finset.range m, if P i then 2 ^ i else 0

lemma geom (m : ℕ) : (∑ i ∈ Finset.range m, (2 : ℕ) ^ i) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma S_le (m : ℕ) (P : ℕ → Prop) : S m P + 1 ≤ 2 ^ m := by
  rw [← geom m]
  apply Nat.succ_le_succ
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp

lemma S_false {m : ℕ} {P : ℕ → Prop} (h : ∀ i < m, ¬ P i) : S m P = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg (h i (Finset.mem_range.mp hi))]

lemma S_true {m : ℕ} {P : ℕ → Prop} (h : ∀ i < m, P i) : S m P + 1 = 2 ^ m := by
  rw [← geom m]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (h i (Finset.mem_range.mp hi))]

lemma S_step {m j : ℕ} {P Q : ℕ → Prop} (hj : j < m) (hlow : ∀ i < j, P i) (hPj : ¬ P j)
    (hQ1 : ∀ i < j, ¬ Q i) (hQj : Q j) (hQ2 : ∀ i, j < i → i < m → (Q i ↔ P i)) :
    S m Q = S m P + 1 := by
  unfold S
  rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ m from hj),
    ← Finset.sum_range_add_sum_Ico (fun i => if P i then 2 ^ i else 0) (show j + 1 ≤ m from hj),
    Finset.sum_range_succ, Finset.sum_range_succ, if_pos hQj, if_neg hPj]
  have e1 : ∑ i ∈ Finset.range j, (if Q i then (2 : ℕ) ^ i else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => if_neg (hQ1 i (Finset.mem_range.mp hi)))
  have e2 : ∑ i ∈ Finset.range j, (if P i then (2 : ℕ) ^ i else 0)
      = ∑ i ∈ Finset.range j, (2 : ℕ) ^ i :=
    Finset.sum_congr rfl (fun i hi => if_pos (hlow i (Finset.mem_range.mp hi)))
  have e3 : ∑ i ∈ Finset.Ico (j + 1) m, (if Q i then (2 : ℕ) ^ i else 0)
      = ∑ i ∈ Finset.Ico (j + 1) m, (if P i then (2 : ℕ) ^ i else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    have := hQ2 i (by omega) hi.2
    by_cases hp : P i
    · rw [if_pos hp, if_pos (this.mpr hp)]
    · rw [if_neg hp, if_neg (fun hq => hp (this.mp hq))]
  rw [e1, e2, e3]
  have := geom j
  omega

variable {k ℓ : ℕ}

def β (a : Address k ℓ) (pos : ℕ) : Prop :=
  ∃ (i : Fin k) (r : Fin ℓ), i.val + 1 < k ∧ dataPos k i r = pos ∧ a.1 i r = 1

lemma dataPos_lt (i : Fin k) (r : Fin ℓ) (hi : i.val + 1 < k) : dataPos k i r < (k - 1) * ℓ := by
  unfold dataPos
  have h1 : (r.val + 1) * (k - 1) ≤ ℓ * (k - 1) := Nat.mul_le_mul_right _ r.isLt
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ℓ] at h1
  omega

lemma dataPos_inj {i i' : Fin k} {r r' : Fin ℓ} (hi : i.val + 1 < k) (hi' : i'.val + 1 < k)
    (h : dataPos k i r = dataPos k i' r') : i = i' ∧ r = r' := by
  unfold dataPos at h
  have hi1 : i.val < k - 1 := by omega
  have hi2 : i'.val < k - 1 := by omega
  have h1 := congrArg (· % (k - 1)) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at h1
  have h2 : r.val * (k - 1) = r'.val * (k - 1) := by omega
  have h3 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) h2
  exact ⟨Fin.ext h1, Fin.ext h3⟩

lemma exists_dataPos (hk : 2 ≤ k) {pos : ℕ} (h : pos < (k - 1) * ℓ) :
    ∃ (i : Fin k) (r : Fin ℓ), i.val + 1 < k ∧ dataPos k i r = pos := by
  have hm := Nat.mod_lt pos (show 0 < k - 1 by omega)
  refine ⟨⟨pos % (k - 1), by omega⟩, ⟨pos / (k - 1), Nat.div_lt_of_lt_mul h⟩, ?_, ?_⟩
  · show pos % (k - 1) + 1 < k
    omega
  · exact Nat.div_add_mod' pos (k - 1)

lemma β_iff (a : Address k ℓ) (i : Fin k) (r : Fin ℓ) (hi : i.val + 1 < k) :
    β a (dataPos k i r) ↔ a.1 i r = 1 := by
  constructor
  · rintro ⟨i', r', hi', hp, h1⟩
    obtain ⟨rfl, rfl⟩ := dataPos_inj hi' hi hp
    exact h1
  · intro h
    exact ⟨i, r, hi, rfl, h⟩

lemma zmod2_ne_one : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide

lemma act_id (a : Address k ℓ) : (BlockPerm.id : BlockPerm k ℓ).act a = a := by
  apply Subtype.ext
  funext j
  show a.1 j + 0 = a.1 j
  simp

lemma step_apply (a : Address k ℓ) (j : ℕ) (i : Fin k) (r : Fin ℓ) (hi : i.val + 1 < k) :
    ((stepPerm k ℓ j).act a).1 i r = a.1 i r + (if dataPos k i r ≤ j then 1 else 0) := by
  show a.1 i r + withChecksum (fun i r => if dataPos k i r ≤ j then (1 : ZMod 2) else 0) i r = _
  simp [withChecksum, hi]

lemma addr_ext {a b : Address k ℓ} (h : ∀ i : Fin k, i.val + 1 < k → a.1 i = b.1 i) : a = b := by
  apply Subtype.ext
  funext i
  by_cases hi : i.val + 1 < k
  · exact h i hi
  · have key : ∀ c : Address k ℓ, c.1 i = ∑ i' ∈ Finset.univ.erase i, c.1 i' := by
      intro c
      have h2 := c.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
      have h3 : c.1 i + c.1 i = 0 := by
        funext r
        exact CharTwo.add_self_eq_zero _
      calc c.1 i = c.1 i + (c.1 i + ∑ i' ∈ Finset.univ.erase i, c.1 i') := by rw [h2, add_zero]
        _ = (c.1 i + c.1 i) + ∑ i' ∈ Finset.univ.erase i, c.1 i' := by rw [add_assoc]
        _ = _ := by rw [h3, zero_add]
    rw [key a, key b]
    apply Finset.sum_congr rfl
    intro i' hi'
    rw [Finset.mem_erase] at hi'
    apply h
    have h1 : i'.val ≠ i.val := fun hh => hi'.1 (Fin.ext hh)
    have := i'.isLt
    have := i.isLt
    omega

noncomputable def val (a : Address k ℓ) : ℕ := S ((k - 1) * ℓ) (β a)

lemma val_step (hk : 2 ≤ k) {a : Address k ℓ} {j : ℕ} (hj : j < (k - 1) * ℓ) (hp : HasPrefix a j) :
    val ((stepPerm k ℓ j).act a) = val a + 1 := by
  apply S_step hj
  · intro i hi
    obtain ⟨i0, r0, h0, rfl⟩ := exists_dataPos hk (lt_trans hi hj)
    exact ⟨i0, r0, h0, rfl, (hp i0 r0 h0).1 hi⟩
  · rintro ⟨i0, r0, h0, hpos, h1⟩
    rw [(hp i0 r0 h0).2 hpos] at h1
    exact zero_ne_one h1
  · rintro i hi ⟨i0, r0, h0, hpos, h1⟩
    rw [step_apply _ _ _ _ h0, if_pos (by omega), (hp i0 r0 h0).1 (by omega)] at h1
    revert h1
    decide
  · obtain ⟨i0, r0, h0, hpos⟩ := exists_dataPos hk hj
    refine ⟨i0, r0, h0, hpos, ?_⟩
    rw [step_apply _ _ _ _ h0, if_pos (by omega), (hp i0 r0 h0).2 hpos]
    decide
  · intro i hi him
    constructor
    · rintro ⟨i0, r0, h0, hpos, h1⟩
      rw [step_apply _ _ _ _ h0, if_neg (by omega), add_zero] at h1
      exact ⟨i0, r0, h0, hpos, h1⟩
    · rintro ⟨i0, r0, h0, hpos, h1⟩
      refine ⟨i0, r0, h0, hpos, ?_⟩
      rw [step_apply _ _ _ _ h0, if_neg (by omega), add_zero]
      exact h1

lemma val_start : val (counterStart k ℓ) = 0 := by
  apply S_false
  rintro i _ ⟨i0, r0, h0, hpos, h1⟩
  exact zero_ne_one h1

lemma end_apply (i : Fin k) (hi : i.val + 1 < k) : (counterEnd k ℓ).1 i = fun _ => 1 := by
  show withChecksum (fun _ _ => (1 : ZMod 2)) i = _
  simp [withChecksum, hi]

lemma val_end (hk : 2 ≤ k) : val (counterEnd k ℓ) + 1 = 2 ^ ((k - 1) * ℓ) := by
  apply S_true
  intro i hi
  obtain ⟨i0, r0, h0, rfl⟩ := exists_dataPos hk hi
  refine ⟨i0, r0, h0, rfl, ?_⟩
  rw [end_apply i0 h0]

lemma dichotomy (hk : 2 ≤ k) (a : Address k ℓ) :
    (∃ j, j < (k - 1) * ℓ ∧ HasPrefix a j) ∨ (∀ pos < (k - 1) * ℓ, β a pos) := by
  by_cases hall : ∀ pos < (k - 1) * ℓ, β a pos
  · exact Or.inr hall
  · left
    have hex : ∃ j, j < (k - 1) * ℓ ∧ ¬ β a j := by
      by_contra hc
      apply hall
      intro pos hpos
      by_contra hb
      exact hc ⟨pos, hpos, hb⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_⟩
    intro i r hi
    constructor
    · intro hlt
      have := Nat.find_min hex hlt
      rw [← β_iff a i r hi]
      by_contra hb
      exact this ⟨dataPos_lt i r hi, hb⟩
    · intro heq
      apply zmod2_ne_one
      intro h1
      have h2 := (β_iff a i r hi).mpr h1
      rw [heq] at h2
      exact (Nat.find_spec hex).2 h2

lemma eq_end (hk : 2 ≤ k) {a : Address k ℓ} (h : val a + 1 = 2 ^ ((k - 1) * ℓ)) :
    a = counterEnd k ℓ := by
  rcases dichotomy hk a with ⟨j, hj, hp⟩ | hall
  · have h1 := val_step hk hj hp
    have h2 := S_le ((k - 1) * ℓ) (β ((stepPerm k ℓ j).act a))
    unfold val at h1 h
    omega
  · apply addr_ext
    intro i hi
    rw [end_apply i hi]
    funext r
    exact (β_iff a i r hi).mp (hall _ (dataPos_lt i r hi))

lemma supp_sub {a b : Address k ℓ} (h : a.supp ⊆ b.supp) : a = b := by
  apply Subtype.ext
  funext i
  have h1 : (i, a.1 i) ∈ a.supp := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨i', -, h2⟩ := Finset.mem_image.mp (h h1)
  have h3 : i' = i := congrArg Prod.fst h2
  subst h3
  exact (congrArg Prod.snd h2).symm

lemma prefix_of_sub {a : Address k ℓ} {j : ℕ} (h : a.supp ⊆ prefixDom k ℓ j) : HasPrefix a j := by
  intro i r hi
  have h1 : (i, a.1 i) ∈ a.supp := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨-, a', hp, h2⟩ := Finset.mem_filter.mp (h h1)
  obtain ⟨i', -, h3⟩ := Finset.mem_image.mp h2
  have h4 : i' = i := congrArg Prod.fst h3
  subst h4
  have h5 : a'.1 i' = a.1 i' := congrArg Prod.snd h3
  rw [← h5]
  exact hp i' r hi

lemma sub_of_prefix {a : Address k ℓ} {j : ℕ} (h : HasPrefix a j) : a.supp ⊆ prefixDom k ℓ j := by
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, h, hc⟩

/-! ### generic parity system facts -/

section generic
variable {V : Type*} (P : ParitySystem V)

lemma K_mono (r n : ℕ) : P.K r ⊆ P.K (r + n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans Set.subset_union_left

lemma K_prop {h : Finset V} (hh : h ∈ P.eqs) {X Y : V} (hne : X ≠ Y)
    (hchar : ∀ Z, Z ∈ h ↔ Z = X ∨ Z = Y) (b : ZMod 2) (r : ℕ) (hY : (Y, b) ∈ P.K r) :
    (X, b) ∈ P.K (r + 1) := by
  have he : h.erase X = {Y} := by
    ext Z
    rw [Finset.mem_erase, hchar, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · rintro rfl
      exact ⟨fun h => hne h.symm, Or.inr rfl⟩
  refine Or.inr ⟨h, hh, (hchar X).mpr (Or.inl rfl), fun _ => b, ?_, ?_⟩
  · intro Z hZ
    rw [he, Finset.mem_singleton] at hZ
    rw [hZ]
    exact hY
  · rw [he, Finset.sum_singleton]

lemma K_upper (ρ : V → ℕ) (N : ℕ)
    (hinit : ∀ X b, (X, b) ∈ P.init → (b = 0 ∧ ρ X = 0) ∨ (b = 1 ∧ N ≤ ρ X + 1))
    (heq : ∀ h ∈ P.eqs, ∃ X Y, X ≠ Y ∧ (∀ Z, Z ∈ h ↔ Z = X ∨ Z = Y) ∧
      ρ X ≤ ρ Y + 1 ∧ ρ Y ≤ ρ X + 1) (r : ℕ) :
    ∀ X b, (X, b) ∈ P.K r → (b = 0 ∧ ρ X ≤ r) ∨ (b = 1 ∧ N ≤ ρ X + 1 + r) := by
  induction r with
  | zero =>
    intro X b hX
    rcases hinit X b hX with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
  | succ r ih =>
    intro X b hX
    rcases hX with hX | ⟨h, hh, hXh, bf, hall, hsum⟩
    · rcases ih X b hX with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
    · obtain ⟨X0, Y0, hne, hchar, hr1, hr2⟩ := heq h hh
      simp only at hXh hall hsum
      have main : ∀ X1 Y1 : V, X1 ≠ Y1 → (∀ Z, Z ∈ h ↔ Z = X1 ∨ Z = Y1) → ρ X1 ≤ ρ Y1 + 1 →
          ρ Y1 ≤ ρ X1 + 1 → X = X1 → (b = 0 ∧ ρ X ≤ r + 1) ∨ (b = 1 ∧ N ≤ ρ X + 1 + (r + 1)) := by
        intro X1 Y1 hne1 hchar1 hρ hρ' hXX
        subst hXX
        have he : h.erase X = {Y1} := by
          ext Z
          rw [Finset.mem_erase, hchar1, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2 | h2⟩
            · exact absurd h2 h1
            · exact h2
          · rintro rfl
            exact ⟨fun h => hne1 h.symm, Or.inr rfl⟩
        rw [he, Finset.sum_singleton] at hsum
        have hY := hall Y1 (by rw [he]; exact Finset.mem_singleton_self _)
        rw [← hsum] at hY
        rcases ih Y1 b hY with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩
      rcases (hchar X).mp hXh with hx | hx
      · exact main X0 Y0 hne hchar hr1 hr2 hx
      · exact main Y0 X0 hne.symm (fun Z => by rw [hchar Z, or_comm]) hr2 hr1 hx

end generic

/-! ### the counter -/

noncomputable def ρ : CounterLoc ((k - 1) * ℓ) × Address k ℓ → ℕ
  | (.z0, _) => 0
  | (.main, a) => 1 + 3 * val a
  | (.p _, a) => 2 + 3 * val a
  | (.q _, a) => 3 + 3 * val a
  | (.z1, _) => 3 * 2 ^ ((k - 1) * ℓ) - 1

lemma link_char (e : CounterSchema ((k - 1) * ℓ)) (a : Address k ℓ) :
    ((counterSchema k ℓ e).u, (counterSchema k ℓ e).σ.act a) ≠
      ((counterSchema k ℓ e).v, (counterSchema k ℓ e).τ.act a) ∧
    ∀ Z, Z ∈ (counterSchema k ℓ e).equation a ↔
      Z = ((counterSchema k ℓ e).u, (counterSchema k ℓ e).σ.act a) ∨
      Z = ((counterSchema k ℓ e).v, (counterSchema k ℓ e).τ.act a) := by
  cases e <;> refine ⟨by simp [counterSchema], fun Z => ?_⟩ <;>
    simp [EquationSchema.equation, counterSchema]

lemma link (e : CounterSchema ((k - 1) * ℓ)) (a : Address k ℓ)
    (ha : a.supp ⊆ (counterSchema k ℓ e).dom) (b : ZMod 2) (r : ℕ) :
    ((((counterSchema k ℓ e).u, (counterSchema k ℓ e).σ.act a), b) ∈ (counter k ℓ).toParity.K r →
      (((counterSchema k ℓ e).v, (counterSchema k ℓ e).τ.act a), b) ∈
        (counter k ℓ).toParity.K (r + 1)) ∧
    ((((counterSchema k ℓ e).v, (counterSchema k ℓ e).τ.act a), b) ∈ (counter k ℓ).toParity.K r →
      (((counterSchema k ℓ e).u, (counterSchema k ℓ e).σ.act a), b) ∈
        (counter k ℓ).toParity.K (r + 1)) := by
  have hmem : (counterSchema k ℓ e).equation a ∈ (counter k ℓ).toParity.eqs := ⟨e, a, ha, rfl⟩
  obtain ⟨hne, hchar⟩ := link_char e a
  exact ⟨K_prop _ hmem hne.symm (fun Z => by rw [hchar Z, or_comm]) b r,
    K_prop _ hmem hne hchar b r⟩

lemma upper (hk : 2 ≤ k) (r : ℕ) (hc : (counter k ℓ).toParity.HasConflict r) :
    3 * 2 ^ ((k - 1) * ℓ) ≤ 2 * r + 1 := by
  obtain ⟨X, h0, h1⟩ := hc
  have key := K_upper (counter k ℓ).toParity ρ (3 * 2 ^ ((k - 1) * ℓ)) ?_ ?_ r
  · rcases key X 0 h0 with ⟨-, a0⟩ | ⟨a0, -⟩
    · rcases key X 1 h1 with ⟨a1, -⟩ | ⟨-, a1⟩
      · exact absurd a1 (by decide)
      · omega
    · exact absurd a0 (by decide)
  · rintro ⟨loc, a⟩ b ⟨hi, -⟩
    have hpos : 0 < 2 ^ ((k - 1) * ℓ) := by positivity
    cases loc <;> simp [counter] at hi
    · left; exact ⟨hi.symm, rfl⟩
    · right; refine ⟨hi.symm, ?_⟩
      show 3 * 2 ^ ((k - 1) * ℓ) ≤ 3 * 2 ^ ((k - 1) * ℓ) - 1 + 1
      omega
  · rintro h ⟨e, a, ha, rfl⟩
    obtain ⟨hne, hchar⟩ := link_char e a
    refine ⟨_, _, hne, hchar, ?_⟩
    have hpos : 0 < 2 ^ ((k - 1) * ℓ) := by positivity
    cases e with
    | vp j => simp only [counterSchema, act_id, ρ]; omega
    | pq j => simp only [counterSchema, act_id, ρ]; omega
    | qv j =>
      have := val_step hk j.isLt (prefix_of_sub ha)
      simp only [counterSchema, act_id, ρ]
      omega
    | start =>
      have : a = counterStart k ℓ := supp_sub ha
      subst this
      have := val_start (k := k) (ℓ := ℓ)
      simp only [counterSchema, act_id, ρ]
      omega
    | stop =>
      have : a = counterEnd k ℓ := supp_sub ha
      subst this
      have := val_end (k := k) (ℓ := ℓ) hk
      simp only [counterSchema, act_id, ρ]
      omega

noncomputable def chain (k ℓ : ℕ) : ℕ → Address k ℓ
  | 0 => counterStart k ℓ
  | n + 1 => if h : ∃ j, j < (k - 1) * ℓ ∧ HasPrefix (chain k ℓ n) j then
      (stepPerm k ℓ (Classical.choose h)).act (chain k ℓ n) else chain k ℓ n

lemma chain_val (hk : 2 ≤ k) (n : ℕ) (hn : n + 1 ≤ 2 ^ ((k - 1) * ℓ)) :
    val (chain k ℓ n) = n ∧ (n + 2 ≤ 2 ^ ((k - 1) * ℓ) → ∃ j, j < (k - 1) * ℓ ∧
      HasPrefix (chain k ℓ n) j ∧ chain k ℓ (n + 1) = (stepPerm k ℓ j).act (chain k ℓ n)) := by
  induction n with
  | zero =>
    refine ⟨val_start, fun h2 => ?_⟩
    have hex : ∃ j, j < (k - 1) * ℓ ∧ HasPrefix (chain k ℓ 0) j := by
      rcases dichotomy hk (chain k ℓ 0) with h | h
      · exact h
      · have h3 := S_true h
        have h4 : val (chain k ℓ 0) = 0 := val_start
        unfold val at h4
        omega
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos hex]
  | succ n ih =>
    obtain ⟨hv, hs⟩ := ih (by omega)
    obtain ⟨j, hj, hp, heq⟩ := hs (by omega)
    have hv1 : val (chain k ℓ (n + 1)) = n + 1 := by
      rw [heq, val_step hk hj hp, hv]
    refine ⟨hv1, fun h2 => ?_⟩
    have hex : ∃ j, j < (k - 1) * ℓ ∧ HasPrefix (chain k ℓ (n + 1)) j := by
      rcases dichotomy hk (chain k ℓ (n + 1)) with h | h
      · exact h
      · have h3 := S_true h
        unfold val at hv1
        omega
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos hex]

lemma fwd (hk : 2 ≤ k) (n : ℕ) (hn : n + 1 ≤ 2 ^ ((k - 1) * ℓ)) :
    ((CounterLoc.main, chain k ℓ n), (0 : ZMod 2)) ∈ (counter k ℓ).toParity.K (1 + 3 * n) := by
  induction n with
  | zero =>
    have h0 : ((CounterLoc.z0, counterStart k ℓ), (0 : ZMod 2)) ∈ (counter k ℓ).toParity.K 0 := by
      show _ ∧ _
      exact ⟨rfl, le_rfl⟩
    have h := (link (k := k) (ℓ := ℓ) .start (counterStart k ℓ) le_rfl 0 0).1
    simp only [counterSchema, act_id] at h
    exact h h0
  | succ n ih =>
    have ih := ih (by omega)
    obtain ⟨j, hj, hp, heq⟩ := (chain_val (k := k) (ℓ := ℓ) hk n (by omega)).2 (by omega)
    have h1 := (link (k := k) (ℓ := ℓ) (.vp ⟨j, hj⟩) (chain k ℓ n) (sub_of_prefix hp) 0 (1 + 3 * n)).1
    have h2 := (link (k := k) (ℓ := ℓ) (.pq ⟨j, hj⟩) (chain k ℓ n) (sub_of_prefix hp) 0 (1 + 3 * n + 1)).1
    have h3 := (link (k := k) (ℓ := ℓ) (.qv ⟨j, hj⟩) (chain k ℓ n) (sub_of_prefix hp) 0 (1 + 3 * n + 1 + 1)).1
    simp only [counterSchema, act_id] at h1 h2 h3
    rw [heq]
    have := h3 (h2 (h1 ih))
    convert this using 2
    omega

lemma bwd (hk : 2 ≤ k) (d : ℕ) (hd : d + 1 ≤ 2 ^ ((k - 1) * ℓ)) :
    ((CounterLoc.main, chain k ℓ (2 ^ ((k - 1) * ℓ) - 1 - d)), (1 : ZMod 2)) ∈
      (counter k ℓ).toParity.K (1 + 3 * d) := by
  induction d with
  | zero =>
    have hpos : 0 < 2 ^ ((k - 1) * ℓ) := by positivity
    have hle : 2 ^ ((k - 1) * ℓ) - 1 + 1 ≤ 2 ^ ((k - 1) * ℓ) := by omega
    have hv := (chain_val (k := k) (ℓ := ℓ) hk (2 ^ ((k - 1) * ℓ) - 1) hle).1
    have he : chain k ℓ (2 ^ ((k - 1) * ℓ) - 1 - 0) = counterEnd k ℓ := by
      apply eq_end hk
      rw [Nat.sub_zero, hv]
      omega
    rw [he]
    have h0 : ((CounterLoc.z1, counterEnd k ℓ), (1 : ZMod 2)) ∈ (counter k ℓ).toParity.K 0 := by
      show _ ∧ _
      exact ⟨rfl, le_rfl⟩
    have h := (link (k := k) (ℓ := ℓ) .stop (counterEnd k ℓ) le_rfl 1 0).1
    simp only [counterSchema, act_id] at h
    exact h h0
  | succ d ih =>
    have ih := ih (by omega)
    obtain ⟨j, hj, hp, heq⟩ :=
      (chain_val (k := k) (ℓ := ℓ) hk (2 ^ ((k - 1) * ℓ) - 1 - (d + 1)) (by omega)).2 (by omega)
    have hidx : 2 ^ ((k - 1) * ℓ) - 1 - (d + 1) + 1 = 2 ^ ((k - 1) * ℓ) - 1 - d := by omega
    rw [hidx] at heq
    rw [heq] at ih
    set a := chain k ℓ (2 ^ ((k - 1) * ℓ) - 1 - (d + 1)) with ha
    have h1 := (link (k := k) (ℓ := ℓ) (.vp ⟨j, hj⟩) a (sub_of_prefix hp) 1 (1 + 3 * d + 1 + 1)).2
    have h2 := (link (k := k) (ℓ := ℓ) (.pq ⟨j, hj⟩) a (sub_of_prefix hp) 1 (1 + 3 * d + 1)).2
    have h3 := (link (k := k) (ℓ := ℓ) (.qv ⟨j, hj⟩) a (sub_of_prefix hp) 1 (1 + 3 * d)).2
    simp only [counterSchema, act_id] at h1 h2 h3
    have := h1 (h2 (h3 ih))
    convert this using 2
    omega

lemma lower (hk : 2 ≤ k) (hm : 1 ≤ (k - 1) * ℓ) :
    (counter k ℓ).toParity.HasConflict (3 * 2 ^ ((k - 1) * ℓ - 1)) := by
  obtain ⟨m', hm'⟩ : ∃ m', (k - 1) * ℓ = m' + 1 := ⟨(k - 1) * ℓ - 1, by omega⟩
  have hpow : 2 ^ ((k - 1) * ℓ) = 2 * 2 ^ ((k - 1) * ℓ - 1) := by
    rw [hm', Nat.add_sub_cancel, pow_succ, mul_comm]
  have hpos : 0 < 2 ^ ((k - 1) * ℓ - 1) := by positivity
  set M := 2 ^ ((k - 1) * ℓ - 1) with hM
  have hf := fwd (k := k) (ℓ := ℓ) hk (M - 1) (by omega)
  have hb := bwd (k := k) (ℓ := ℓ) hk (M - 1) (by omega)
  obtain ⟨j, hj, hp, heq⟩ := (chain_val (k := k) (ℓ := ℓ) hk (M - 1) (by omega)).2 (by omega)
  have hidx : 2 ^ ((k - 1) * ℓ) - 1 - (M - 1) = M - 1 + 1 := by omega
  rw [hidx, heq] at hb
  set a := chain k ℓ (M - 1) with ha
  have h1 := (link (k := k) (ℓ := ℓ) (.vp ⟨j, hj⟩) a (sub_of_prefix hp) 0 (1 + 3 * (M - 1))).1
  have h2 := (link (k := k) (ℓ := ℓ) (.pq ⟨j, hj⟩) a (sub_of_prefix hp) 0 (1 + 3 * (M - 1) + 1)).1
  have h3 := (link (k := k) (ℓ := ℓ) (.qv ⟨j, hj⟩) a (sub_of_prefix hp) 1 (1 + 3 * (M - 1))).2
  simp only [counterSchema, act_id] at h1 h2 h3
  have q0 := h2 (h1 hf)
  have q1 := h3 hb
  refine ⟨(CounterLoc.q ⟨j, hj⟩, a), ?_, ?_⟩
  · convert q0 using 2
    omega
  · have := K_mono (counter k ℓ).toParity (1 + 3 * (M - 1) + 1) 1 q1
    convert this using 2
    omega

end IPWL414

open IPWL414 in
theorem solution (k ℓ : ℕ) (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    (counter k ℓ).toParity.τ = ((3 * 2 ^ ((k - 1) * ℓ - 1) : ℕ) : ℕ∞) := by
  have hk2 : 2 ≤ k := by omega
  have hm : 1 ≤ (k - 1) * ℓ := Nat.mul_pos (by omega) hℓ
  apply le_antisymm
  · exact iInf₂_le (3 * 2 ^ ((k - 1) * ℓ - 1)) (lower hk2 hm)
  · apply le_iInf₂
    intro r hc
    have h := upper hk2 r hc
    obtain ⟨m', hm'⟩ : ∃ m', (k - 1) * ℓ = m' + 1 := ⟨(k - 1) * ℓ - 1, by omega⟩
    have hpow : 2 ^ ((k - 1) * ℓ) = 2 * 2 ^ ((k - 1) * ℓ - 1) := by
      rw [hm', Nat.add_sub_cancel, pow_succ, mul_comm]
    exact_mod_cast (by omega : 3 * 2 ^ ((k - 1) * ℓ - 1) ≤ r)
