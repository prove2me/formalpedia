-- Prove2me | solution 1 for P06_SeparatorDegreeEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:07:57.963282+00:00
-- url     : https://prove2.me/submissions/c55a0553-3815-4977-a391-4cfc8256799a

import Definitions.hex_f7.hex_54.Def_P06_SeparatorEnvelopeModel
import Mathlib.Tactic.Ring

noncomputable section
namespace SeparatorIPS
open MvPolynomial
variable {V W T : Type}

theorem subst_le (f : V → P W) (h : ∀ i, (f i).totalDegree ≤ 1) (p : P V) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply le_trans _ (le_totalDegree hs)
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (h i)).trans (Nat.mul_one _).le)

theorem plug_line [Fintype T] (f c : T → P V) :
    plug f (line c) = ∑ j, c j * f j := by
  have eq : (plug f).comp (rename Sum.inl) = AlgHom.id K (P V) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, plug, aeval_X]; rfl
  rw [line, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, ← AlgHom.comp_apply, eq, plug, aeval_X]; rfl

theorem isolate [Fintype T] (c : T → P V) (j : T) (hj : c j ≠ 0) :
    (c j).totalDegree + 1 ≤ (line c).totalDegree := by
  classical
  let f : V ⊕ T → P (V ⊕ T) := Sum.elim (fun i => X (.inl i))
    (fun t => if t = j then X (.inr j) else 0)
  have hr : (aeval f).comp (rename Sum.inl) = (rename (R := K) (Sum.inl : V → V ⊕ T)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, aeval_X]; rfl
  have hh : aeval f (line c) = rename Sum.inl (c j) * X (.inr j) := by
    rw [line, map_sum, Finset.sum_eq_single j]
    · rw [map_mul, ← AlgHom.comp_apply, hr, aeval_X]; simp [f]
    · intro i _ hi
      rw [map_mul, aeval_X]; simp [f, hi]
    · simp
  have h := subst_le f (by
    rintro (i | t)
    · simp [f]
    · simp only [f, Sum.elim_inr]; split <;> simp) (line c)
  have back : aeval (Sum.elim X (fun _ : T => (0 : P V))) (rename Sum.inl (c j)) = c j := by
    rw [aeval_rename]
    change aeval X (c j) = c j
    rw [aeval_X_left]; rfl
  have hz : (rename (Sum.inl : V → V ⊕ T) (c j)) ≠ 0 := by
    intro he; rw [he, map_zero] at back; exact hj back.symm
  rw [hh, totalDegree_mul_of_isDomain hz (X_ne_zero _), totalDegree_X] at h
  have h' := subst_le (Sum.elim X (fun _ : T => (0 : P V)))
    (by rintro (i | t) <;> simp) (rename Sum.inl (c j))
  rw [back] at h'
  exact (Nat.add_le_add_right h' 1).trans h

theorem linear_iff [Fintype T] (f : T → P V) (d : ℕ) : linear f d ↔
    ∃ c : T → P V, (∀ j, (c j).totalDegree + 1 ≤ d) ∧ ∑ j, c j * f j = 1 := by
  simp only [linear, plug_line, Pi.zero_apply, mul_zero, Finset.sum_const_zero, true_and]
  constructor
  · rintro ⟨c, hd, he⟩
    have ex : ∃ j, c j ≠ 0 := by
      by_contra! hz
      simp [hz] at he
    obtain ⟨i, hi⟩ := ex
    refine ⟨c, fun j => ?_, he⟩
    by_cases h : c j = 0
    · rw [h, totalDegree_zero]
      exact (Nat.add_le_add_right (Nat.zero_le _) 1).trans ((isolate c i hi).trans hd)
    exact (isolate c j h).trans hd
  · rintro ⟨c, hd, he⟩
    refine ⟨c, totalDegree_finsetSum_le fun j _ => ?_, he⟩
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    exact (Nat.add_le_add_right (totalDegree_rename_le _ _) 1).trans (hd j)

variable {k n m : ℕ}

def pin (a : Branch k) : Raw k n → P (Fin n) :=
  Sum.elim (fun i => if a i then 1 else 0) X

theorem pin_le (a : Branch k) (x : Raw k n) : (pin a x).totalDegree ≤ 1 := by
  cases x with
  | inl i => simp only [pin, Sum.elim_inl]; split <;> simp
  | inr i => simp [pin]

namespace Formula
variable (F : Formula k n m) (a : Branch k)

theorem specialize (s : Slot k n m) : aeval (pin a) (F.full s) = F.residual a s := by
  rcases s with j | i | i
  · rw [full, residual, map_mul, map_prod, aeval_rename]
    have he : pin (n := n) a ∘ Sum.inr = X := rfl
    rw [he, aeval_X_left, AlgHom.id_apply]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    cases h : F.cut j i with
    | none => simp [factor]
    | some b => cases b <;> simp [factor, bit, pin]
  · rw [full, residual, map_sub, map_pow, aeval_X]
    cases h : a i <;> simp [pin, h]
  · simp [full, residual, pin]

theorem linear_down {d : ℕ} (h : linear F.full d) : linear (F.residual a) d := by
  obtain ⟨c, hc, he⟩ := (linear_iff _ _).mp h
  apply (linear_iff _ _).mpr
  refine ⟨fun j => aeval (pin a) (c j), fun j =>
    (Nat.add_le_add_right (subst_le _ (pin_le a) _) 1).trans (hc j), ?_⟩
  apply_fun aeval (pin (n := n) a) at he
  simpa only [map_sum, map_mul, specialize, map_one] using he

theorem unrestricted_down {d : ℕ} (h : unrestricted F.full d) :
    unrestricted (F.residual a) d := by
  obtain ⟨p, hd, hz, ho⟩ := h
  let g : Raw k n ⊕ Slot k n m → P (Fin n ⊕ Slot k n m) :=
    Sum.elim (fun x => rename Sum.inl (pin a x)) (fun j => X (.inr j))
  have commute (f : Slot k n m → P (Raw k n)) (r : Slot k n m → P (Fin n))
      (hr : ∀ j, aeval (pin a) (f j) = r j) :
      (plug r).comp (aeval g) = (aeval (pin a)).comp (plug f) := by
    apply MvPolynomial.algHom_ext
    rintro (x | j)
    · simp only [AlgHom.comp_apply, plug, aeval_X, g, Sum.elim_inl, aeval_rename]
      change aeval X (pin (n := n) a x) = _
      rw [aeval_X_left]; rfl
    · simp [plug, g, hr]
  have hg (x) : (g x).totalDegree ≤ 1 := by
    rcases x with x | j
    · exact (totalDegree_rename_le _ _).trans (pin_le a x)
    · simp [g]
  refine ⟨aeval g p, (subst_le _ hg p).trans hd, ?_, ?_⟩
  · rw [← AlgHom.comp_apply, commute 0 0 (by simp), AlgHom.comp_apply, hz, map_zero]
  · rw [← AlgHom.comp_apply, commute _ _ (F.specialize a), AlgHom.comp_apply, ho, map_one]

end Formula
end SeparatorIPS
namespace SeparatorIPS
open MvPolynomial
variable {V : Type} {k n m : ℕ}

def guard (a : Branch k) : P (Raw k n) := ∏ i, bit (X (.inl i)) (a i)

theorem guards : (∑ a : Branch k, guard (n := n) a) = 1 := by
  let f : Fin k → Bool → P (Raw k n) := fun i b => bit (X (.inl i)) b
  change (∑ a : Branch k, ∏ i, f i (a i)) = 1
  rw [← Fintype.prod_sum f]
  apply Finset.prod_eq_one
  intro i _
  simp [f, bit]

def missing (x : P V) (b : Bool) : Option Bool → P V
  | none => bit x b
  | some u => if b = u then 1 else 0

theorem missing_mul (x : P V) (b : Bool) (u : Option Bool) :
    missing x b u * factor x u = bit x b * factor (if b then 1 else 0) u := by
  cases u with
  | none => simp [missing, factor]
  | some t => cases b <;> cases t <;> simp [missing, factor, bit]

theorem bit_le (i : V) (b : Bool) : (bit (X i : P V) b).totalDegree ≤ 1 := by
  cases b
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp [bit]

theorem prod_le (f : Fin k → P V) (h : ∀ i, (f i).totalDegree ≤ 1) :
    (∏ i, f i).totalDegree ≤ k := by
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

namespace Formula
variable (F : Formula k n m)

def correction (a : Branch k) : Slot k n m → P (Raw k n)
  | .inl j => ∏ i, missing (X (.inl i)) (a i) (F.cut j i)
  | .inr (.inl _) => 0
  | .inr (.inr _) => guard a

theorem correction_le (a : Branch k) (s : Slot k n m) :
    (F.correction a s).totalDegree ≤ k := by
  rcases s with j | i | i
  · rw [correction]
    apply prod_le
    intro i
    cases F.cut j i with
    | none => exact bit_le _ _
    | some t => simp only [missing]; split <;> simp
  · simp [correction]
  · exact prod_le _ fun _ => bit_le _ _

theorem correction_mul (a : Branch k) (s : Slot k n m) :
    F.correction a s * F.full s = guard a * rename Sum.inr (F.residual a s) := by
  rcases s with j | i | i
  · rw [correction, full, residual, guard, map_mul, map_prod, ← mul_assoc, ← mul_assoc,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [missing_mul]
    cases F.cut j i with
    | none => simp [factor]
    | some t => cases t <;> cases h : a i <;> simp [factor, bit]
  · simp [correction, full, residual]
  · simp [correction, full, residual]

theorem linear_up (d : ℕ) (h : ∀ a, linear (F.residual a) d) : linear F.full (d + k) := by
  choose c hc he using fun a => (linear_iff _ _).mp (h a)
  let term (a : Branch k) (s : Slot k n m) : P (Raw k n) :=
    rename Sum.inr (c a s) * F.correction a s
  apply (linear_iff _ _).mpr
  refine ⟨fun s => ∑ a, term a s, fun s => ?_, ?_⟩
  · have ht (a : Branch k) : (term a s).totalDegree + 1 ≤ d + k := by
      have h₁ := totalDegree_mul (rename (Sum.inr : Fin n → Raw k n) (c a s)) (F.correction a s)
      have h₂ := totalDegree_rename_le (Sum.inr : Fin n → Raw k n) (c a s)
      have h₃ := F.correction_le a s
      have h₄ := hc a s
      unfold term
      omega
    have hd := hc (fun _ => false) s
    have hu : (∑ a, term a s).totalDegree ≤ d + k - 1 :=
      totalDegree_finsetSum_le (fun a _ => by have := ht a; omega)
    change (∑ a, term a s).totalDegree + 1 ≤ d + k
    omega
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Eq.trans _ (guards (k := k) (n := n))
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ s, guard a * rename Sum.inr (c a s * F.residual a s) := by
        apply Finset.sum_congr rfl
        intro s _
        unfold term
        rw [mul_assoc, correction_mul, map_mul]
        ring
      _ = _ := by rw [← Finset.mul_sum, ← map_sum, he a, map_one, mul_one]

end Formula

theorem min_le (B : ℕ → Prop) {d : ℕ} (hd : B d) : minimum B ≤ d := iInf₂_le d hd

theorem witness (B : ℕ → Prop) (d : ℕ) (hd : minimum B ≤ d) : ∃ e, e ≤ d ∧ B e := by
  classical
  by_cases h : ∃ e, B e
  · have low : (Nat.find h : WithTop ℕ) ≤ minimum B :=
      le_iInf₂ fun _ he => WithTop.coe_le_coe.mpr (Nat.find_min' h he)
    exact ⟨_, WithTop.coe_le_coe.mp (low.trans hd), Nat.find_spec h⟩
  · have ht : (⊤ : WithTop ℕ) ≤ minimum B := le_iInf₂ fun e he => (h ⟨e, he⟩).elim
    exact ((WithTop.coe_lt_top d).not_ge (ht.trans hd)).elim

theorem envelope (F : Formula k n m) :
    F.worst unrestricted ≤ minimum (unrestricted F.full) ∧
    F.worst linear ≤ minimum (linear F.full) ∧
    minimum (linear F.full) ≤ F.worst linear + k := by
  refine ⟨iSup_le fun a => le_iInf₂ fun d h => min_le _ (F.unrestricted_down a h),
    iSup_le fun a => le_iInf₂ fun d h => min_le _ (F.linear_down a h), ?_⟩
  by_cases ht : F.worst linear = ⊤
  · rw [ht, WithTop.top_add]; exact le_top
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ht
  rw [← hd]
  apply min_le _ (d := d + k)
  apply F.linear_up
  intro a
  have h : minimum (linear (F.residual a)) ≤ F.worst linear :=
    le_iSup (fun b => minimum (linear (F.residual b))) a
  obtain ⟨e, he, p, hp, hz, ho⟩ := witness _ d (h.trans hd.ge)
  exact ⟨p, hp.trans he, hz, ho⟩

end SeparatorIPS
namespace SeparatorIPS
open MvPolynomial

def short (a : Branch 1) : Slot 1 2 4 → P (Fin 2)
  | .inl j => if (j.val < 2) = (a 0 = false) then 1 else 0
  | .inr _ => 0

theorem branch_one (a : Branch 1) : minimum (linear (sharp.residual a)) = 1 := by
  apply le_antisymm
  · apply min_le _ (d := 1)
    apply (linear_iff _ _).mpr
    refine ⟨short a, ?_, ?_⟩
    · rintro (j | j)
      · rw [short]; split <;> simp
      · simp [short]
    · cases ha : a 0 <;>
        simp [Fintype.sum_sum_type, Fin.sum_univ_four, short, Formula.residual, Formula.tail,
          sharp, Fin.prod_univ_two, factor, bit, ha]
  · apply le_iInf₂
    intro d hd
    obtain ⟨_, hc, _⟩ := (linear_iff _ _).mp hd
    exact WithTop.one_le_coe.mpr (Nat.le_trans (Nat.le_add_left 1 _) (hc (.inl 0)))

def point (u s : K) : Raw 1 2 → K :=
  Sum.elim (fun _ => s) (fun i => if i = 0 then u else 0)

theorem sharp_lower : 2 ≤ minimum (linear sharp.full) := by
  apply le_iInf₂
  intro d h
  suffices hd : 2 ≤ d from WithTop.coe_le_coe.mpr hd
  by_contra! low
  obtain ⟨c, hc, he⟩ := (linear_iff _ _).mp h
  let b := fun j => coeff 0 (c j)
  have cn (j) : c j = C (b j) := totalDegree_eq_zero_iff_eq_C.mp (by have := hc j; omega)
  have ev (u s : K) := congrArg (eval (point u s)) he
  have h₁ := ev 0 0
  have h₂ := ev 1 1
  have h₃ := ev 0 1
  simp only [cn] at h₁ h₂ h₃
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two, Formula.full, Formula.tail,
    sharp, Fin.prod_univ_two, factor, bit, point] at h₁ h₂ h₃
  rw [h₁, h₂] at h₃
  exact (by decide : (1 : K) + 1 ≠ 1) h₃

theorem sharp_two : minimum (linear sharp.full) = 2 := by
  apply le_antisymm _ sharp_lower
  have h : sharp.worst linear ≤ 1 := iSup_le fun a => (branch_one a).le
  exact (envelope sharp).2.2.trans (show sharp.worst linear + 1 ≤ 2 from
    (add_le_add_left h 1).trans (by decide))

end SeparatorIPS

theorem solution : SeparatorIPS.Statement :=
  ⟨SeparatorIPS.envelope, SeparatorIPS.branch_one, SeparatorIPS.sharp_two⟩
