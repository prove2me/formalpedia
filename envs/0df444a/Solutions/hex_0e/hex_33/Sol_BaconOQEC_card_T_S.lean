-- Prove2me | solution 1 for BaconOQEC.card_T_S
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:28:05.198458+00:00
-- url     : https://prove2.me/submissions/b0010975-9083-4995-9a75-2e8411968015

import Mathlib
import Definitions.hex_30.hex_8f.Def_BaconOQEC_InT
import Definitions.hex_5b.hex_4f.Def_BaconOQEC_InCS
import Definitions.hex_3c.hex_55.Def_BaconOQEC_SGroup

namespace BaconOQEC

/-- Split a bit matrix into its first `m` rows and its column parities. -/
def splitCol (m : ℕ) : Bits m ≃ (Fin m → Fin (m + 1) → ZMod 2) × (Fin (m + 1) → ZMod 2) where
  toFun a := (fun i => a i.castSucc, colPar a)
  invFun x := Fin.snoc x.1 (fun j => x.2 j - ∑ i, x.1 i j)
  left_inv a := by
    funext r j
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simp only [Fin.snoc_last, colPar, Fin.sum_univ_castSucc]
      ring
    · simp
  right_inv x := by
    obtain ⟨t, p⟩ := x
    ext i j
    · simp
    · simp [colPar, Fin.sum_univ_castSucc]

lemma card_col (m : ℕ) (P : Set (Fin (m + 1) → ZMod 2)) :
    Nat.card {a : Bits m // colPar a ∈ P} = 2 ^ (m * (m + 1)) * Nat.card P := by
  let e2 : {x : (Fin m → Fin (m + 1) → ZMod 2) × (Fin (m + 1) → ZMod 2) // x.2 ∈ P} ≃
      (Fin m → Fin (m + 1) → ZMod 2) × P :=
    { toFun := fun x => (x.1.1, ⟨x.1.2, x.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e : {a : Bits m // colPar a ∈ P} ≃ (Fin m → Fin (m + 1) → ZMod 2) × P :=
    (Equiv.subtypeEquiv (splitCol m) (fun a => Iff.rfl)).trans e2
  rw [Nat.card_congr e, Nat.card_prod]
  congr 1
  simp [Nat.card_eq_fintype_card, ZMod.card, ← pow_mul, mul_comm]

lemma card_row (m : ℕ) (P : Set (Fin (m + 1) → ZMod 2)) :
    Nat.card {b : Bits m // rowPar b ∈ P} = 2 ^ (m * (m + 1)) * Nat.card P := by
  rw [← card_col m P]
  exact Nat.card_congr
    { toFun := fun b => ⟨fun i j => b.1 j i, b.2⟩
      invFun := fun a => ⟨fun i j => a.1 j i, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma symp_SX {m : ℕ} (a b : Bits m) (i : Fin m) :
    symp (a, b) (SX i) = rowPar b i.castSucc + rowPar b i.succ := by
  simp only [symp, SX, Pi.zero_apply, mul_zero, zero_add]
  rw [Fintype.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne]
  · simp [rowPar,  (Fin.castSucc_lt_succ (i := i)).ne.symm]
  · rintro r ⟨h1, h2⟩
    simp [h1, h2]

lemma symp_SZ {m : ℕ} (a b : Bits m) (j : Fin m) :
    symp (a, b) (SZ j) = colPar a j.castSucc + colPar a j.succ := by
  simp only [symp, SZ, Pi.zero_apply, mul_zero, add_zero]
  rw [Finset.sum_comm, Fintype.sum_eq_add j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne]
  · simp [colPar,  (Fin.castSucc_lt_succ (i := j)).ne.symm]
  · rintro c ⟨h1, h2⟩
    simp [h1, h2]

lemma adj_iff_const {m : ℕ} (f : Fin (m + 1) → ZMod 2) :
    (∀ i : Fin m, f i.castSucc + f i.succ = 0) ↔ f ∈ Set.range (fun c : ZMod 2 => fun _ => c) := by
  constructor
  · intro h
    refine ⟨f 0, funext fun k => ?_⟩
    show f 0 = f k
    induction k using Fin.induction with
    | zero => rfl
    | succ i ih => rw [ih]; exact CharTwo.add_eq_zero.1 (h i)
  · rintro ⟨c, rfl⟩ i
    simp only
    exact CharTwo.add_self_eq_zero c

lemma card_const {m : ℕ} : Nat.card (Set.range (fun c : ZMod 2 => fun (_ : Fin (m + 1)) => c)) = 2 := by
  rw [Nat.card_range_of_injective, Nat.card_eq_fintype_card, ZMod.card]
  intro c d h
  exact congrFun h 0

lemma pair_inj {m : ℕ} (c : Fin m → ZMod 2)
    (h : ∀ r : Fin (m + 1), ∑ i, c i * (if r = i.castSucc ∨ r = i.succ then 1 else 0) = 0) :
    c = 0 := by
  funext ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hr := h ⟨k, by omega⟩
  rw [Finset.sum_eq_single ⟨k, hk⟩] at hr
  · simpa [Fin.ext_iff] using hr
  · intro i _ hne
    by_cases hc : (⟨k, by omega⟩ : Fin (m + 1)) = i.castSucc ∨ (⟨k, by omega⟩ : Fin (m + 1)) = i.succ
    · rcases hc with hc | hc
      · exact absurd (Fin.ext (by simpa [Fin.ext_iff] using hc.symm)) hne
      · have hik : i.val < k := by simp [Fin.ext_iff] at hc; omega
        have := ih i.val hik i.isLt
        simp only [Fin.eta] at this
        simp [this]
    · simp [hc]
  · simp

lemma sgroup_indep (m : ℕ) : LinearIndependent (ZMod 2) (Sum.elim (SX (m := m)) SZ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  have h1 : (fun i => g (Sum.inl i)) = 0 := by
    refine pair_inj _ (fun r => ?_)
    have := congrArg (fun v : Bits m × Bits m => v.1 r 0) hg
    simpa [Prod.fst_sum, Finset.sum_apply, SX, SZ] using this
  have h2 : (fun i => g (Sum.inr i)) = 0 := by
    refine pair_inj _ (fun r => ?_)
    have := congrArg (fun v : Bits m × Bits m => v.2 0 r) hg
    simpa [Prod.snd_sum, Finset.sum_apply, SX, SZ] using this
  rintro (i | i)
  · exact congrFun h1 i
  · exact congrFun h2 i

lemma card_SGroup (m : ℕ) : Nat.card (SGroup m) = 4 ^ m := by
  have h : SGroup m = Submodule.span (ZMod 2) (Set.range (Sum.elim (SX (m := m)) SZ)) := by
    rw [SGroup, Set.Sum.elim_range]
  rw [h, Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_span_eq_card (sgroup_indep m)]
  simp [Nat.card_eq_fintype_card, ZMod.card, ← two_mul, pow_mul]

end BaconOQEC

open BaconOQEC in
theorem solution (m : ℕ) :
    Nat.card {v : Bits m × Bits m // InT v.1 v.2} = 4 ^ (m ^ 2) * Nat.card (SGroup m) ∧
    Nat.card (SGroup m) = 4 ^ m ∧
    Nat.card {v : Bits m × Bits m // InCS v.1 v.2} =
      4 * Nat.card {v : Bits m × Bits m // InT v.1 v.2} := by
  have hT : Nat.card {v : Bits m × Bits m // InT v.1 v.2} = 4 ^ (m * (m + 1)) := by
    have e : {v : Bits m × Bits m // InT v.1 v.2} ≃
        {a : Bits m // colPar a ∈ ({0} : Set _)} × {b : Bits m // rowPar b ∈ ({0} : Set _)} :=
      (Equiv.subtypeEquivRight (fun v => by
        simp [InT, funext_iff])).trans (Equiv.subtypeProdEquivProd)
    rw [Nat.card_congr e, Nat.card_prod, card_col, card_row]
    simp [← mul_pow]
  have hC : Nat.card {v : Bits m × Bits m // InCS v.1 v.2} = 4 ^ (m * (m + 1) + 1) := by
    have e : {v : Bits m × Bits m // InCS v.1 v.2} ≃
        {a : Bits m // colPar a ∈ Set.range (fun c : ZMod 2 => fun (_ : Fin (m + 1)) => c)} ×
          {b : Bits m // rowPar b ∈ Set.range (fun c : ZMod 2 => fun (_ : Fin (m + 1)) => c)} :=
      (Equiv.subtypeEquivRight (fun v => by
        rw [← adj_iff_const, ← adj_iff_const]
        simp only [InCS, symp_SX, symp_SZ]
        exact ⟨fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩,
          fun h i => ⟨h.2 i, h.1 i⟩⟩)).trans (Equiv.subtypeProdEquivProd)
    rw [Nat.card_congr e, Nat.card_prod, card_col, card_row, card_const]
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    ring
  refine ⟨?_, card_SGroup m, ?_⟩
  · rw [hT, card_SGroup]; ring
  · rw [hC, hT, pow_succ]; ring
