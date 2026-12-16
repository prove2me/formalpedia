-- Prove2me | solution 1 for P06NormPowerExactMultiplications
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T05:57:21.972041+00:00
-- url     : https://prove2.me/submissions/b6d02b7d-3460-4036-8413-4732b5814bc7

import Definitions.hex_60.hex_ed.Def_P06NormPowerDAG

namespace NormPower

noncomputable section


def qFromTwoProducts : Poly := (a + b) ^ 2 + a * b

theorem q_eq_two_product_expression : q = qFromTwoProducts := by
  dsimp [q, qFromTwoProducts, a, b]
  ring_nf
  have h3 : (3 : F) = 1 := by decide
  have h3p : (3 : Poly) = 1 := by
    change MvPolynomial.C (3 : F) = MvPolynomial.C (1 : F)
    exact congrArg MvPolynomial.C h3
  rw [h3p]
  ring

theorem q_degreeOf_a : MvPolynomial.degreeOf 0 q = 2 := by
  have ha2 : MvPolynomial.degreeOf 0 (a ^ 2) = 2 := by
    simp [a, MvPolynomial.degreeOf_X_self_pow]
  have hab : MvPolynomial.degreeOf 0 (a * b) = 1 := by
    rw [MvPolynomial.degreeOf_mul_eq]
    · simp [a, b, MvPolynomial.degreeOf_X]
    · exact MvPolynomial.X_ne_zero _
    · exact MvPolynomial.X_ne_zero _
  have hb2 : MvPolynomial.degreeOf 0 (b ^ 2) = 0 := by
    have h := MvPolynomial.degreeOf_pow_le (0 : Fin 2) b 2
    have hb : MvPolynomial.degreeOf 0 b = 0 := by
      simp [b, MvPolynomial.degreeOf_X]
    rw [hb] at h
    exact Nat.le_antisymm (by simpa using h) (Nat.zero_le _)
  have hleft : MvPolynomial.degreeOf 0 (a ^ 2 + a * b) = 2 := by
    rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt]
    · exact ha2
    · rw [hab, ha2]
      omega
  dsimp [q]
  rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt]
  · exact hleft
  · rw [hb2, hleft]
    omega

theorem q_isHomogeneous : MvPolynomial.IsHomogeneous q 2 := by
  have ha : MvPolynomial.IsHomogeneous (a ^ 2) 2 := by
    simpa [a] using MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) 2
  have hab : MvPolynomial.IsHomogeneous (a * b) 2 := by
    simpa [a, b] using
      (MvPolynomial.isHomogeneous_X (R := F) (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X (R := F) (1 : Fin 2))
  have hb : MvPolynomial.IsHomogeneous (b ^ 2) 2 := by
    simpa [b] using MvPolynomial.isHomogeneous_X_pow (R := F) (1 : Fin 2) 2
  dsimp [q]
  exact ha.add hab |>.add hb

theorem q_totalDegree : q.totalDegree = 2 := by
  apply MvPolynomial.IsHomogeneous.totalDegree q_isHomogeneous
  exact MvPolynomial.ne_zero_of_degreeOf_ne_zero (by rw [q_degreeOf_a]; omega)

theorem target_totalDegree (k : ℕ) :
    (q ^ (3 * 2 ^ k)).totalDegree = 6 * 2 ^ k := by
  have hq : q ≠ 0 :=
    MvPolynomial.ne_zero_of_degreeOf_ne_zero (by rw [q_degreeOf_a]; omega)
  have h := MvPolynomial.IsHomogeneous.totalDegree (q_isHomogeneous.pow (3 * 2 ^ k))
    (pow_ne_zero _ hq)
  nlinarith

theorem target_degree_lower_bound (k : ℕ) :
    6 * 2 ^ k ≤ (q ^ (3 * 2 ^ k)).totalDegree := by
  rw [target_totalDegree]

def linearForm (c d : F) : Poly :=
  MvPolynomial.C c * a + MvPolynomial.C d * b

def kernelVector (c d : F) : Fin 2 → F
  | 0 => d
  | 1 => c

theorem eval_q (x : Fin 2 → F) :
    MvPolynomial.eval x q = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by
  simp [q, a, b]

theorem zmodTwo_cases (z : F) : z = 0 ∨ z = 1 := by
  have hv : z.val < 2 := ZMod.val_lt z
  have hcases : z.val = 0 ∨ z.val = 1 := by omega
  have hz : (z.val : F) = z := ZMod.natCast_zmod_val z
  rcases hcases with h | h
  · left
    simpa [h] using hz.symm
  · right
    simpa [h] using hz.symm

theorem zmodTwo_add_self (z : F) : z + z = 0 := by
  rcases zmodTwo_cases z with h | h
  · simp [h]
  · have h11 : (1 : F) + 1 = 0 := by
      calc
        (1 : F) + 1 = 2 := by norm_num
        _ = 0 := ZMod.natCast_self 2
    simpa [h] using h11

theorem eval_q_eq_one_of_nonzero {x : Fin 2 → F} (hx : x ≠ 0) :
    MvPolynomial.eval x q = 1 := by
  rw [eval_q]
  have h0 : x 0 = 0 ∨ x 0 = 1 := zmodTwo_cases (x 0)
  have h1 : x 1 = 0 ∨ x 1 = 1 := zmodTwo_cases (x 1)
  have h2 : (2 : F) = 0 := ZMod.natCast_self 2
  have h11 : (1 : F) + 1 = 0 := by
    calc
      (1 : F) + 1 = 2 := by norm_num
      _ = 0 := h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exfalso
    apply hx
    funext i
    fin_cases i <;> simp [h0, h1]
  all_goals simp [h0, h1, h11]

theorem eval_linearForm_kernel (c d : F) :
    MvPolynomial.eval (kernelVector c d) (linearForm c d) = 0 := by
  simp [linearForm, kernelVector, a, b]
  rw [mul_comm d c]
  exact zmodTwo_add_self (c * d)

theorem kernelVector_ne_zero {c d : F} (hcd : c ≠ 0 ∨ d ≠ 0) :
    kernelVector c d ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  simp [kernelVector] at h0 h1
  rcases hcd with hc | hd
  · exact hc h1
  · exact hd h0

theorem q_pow_no_linear_divisor (n : ℕ) {c d : F}
    (hcd : c ≠ 0 ∨ d ≠ 0) : ¬ linearForm c d ∣ q ^ n := by
  intro hdiv
  rcases hdiv with ⟨r, hr⟩
  let x := kernelVector c d
  have hx : x ≠ 0 := kernelVector_ne_zero hcd
  have hlin : MvPolynomial.eval x (linearForm c d) = 0 := eval_linearForm_kernel c d
  have hq : MvPolynomial.eval x q = 1 := eval_q_eq_one_of_nonzero hx
  have hpow : MvPolynomial.eval x (q ^ n) = 1 := by
    simp [map_pow, hq]
  have heval := congrArg (MvPolynomial.eval x) hr
  simp [map_mul, hlin, hpow] at heval

def restrictA (p : Poly) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C (fun i => if i = 0 then Polynomial.X else 0) p

def restrictB (p : Poly) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C (fun i => if i = 1 then Polynomial.X else 0) p

def restrictDiag (p : Poly) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) p

def HasFullLineDegree (p : Poly) : Prop :=
  (restrictA p).natDegree = p.totalDegree ∧
    (restrictB p).natDegree = p.totalDegree ∧
    (restrictDiag p).natDegree = p.totalDegree

def fullLineBound : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ m

def lineA : Fin 2 → Polynomial F := fun x => if x = 0 then Polynomial.X else 0
def lineB : Fin 2 → Polynomial F := fun x => if x = 1 then Polynomial.X else 0
def lineDiag : Fin 2 → Polynomial F := fun _ => Polynomial.X

theorem fin2_finsupp_sum (s : Fin 2 →₀ ℕ) :
    (s.sum fun _ e => e) = s 0 + s 1 := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Fin.sum_univ_succ]

theorem totalDegree_le_one_form (p : Poly) (hp : p.totalDegree ≤ 1) :
    ∃ c₀ c₁ c₂ : F, p = MvPolynomial.C c₀ +
      MvPolynomial.monomial (Finsupp.single 0 1) c₁ +
      MvPolynomial.monomial (Finsupp.single 1 1) c₂ := by
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have he₀ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) h
    simp [e₀] at h0
  have he₁ne : e₁ ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) h
    simp [e₁] at h1
  have he₀₁ : e₀ ≠ e₁ := by
    intro h
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) h
    simp [e₀, e₁] at h0
  have hzeroe₀ : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) h
    simp at h0
  have hzeroe₁ : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) h
    simp at h1
  have he₀₁' : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ => x 0) h
    simp at h0
  let c₀ := MvPolynomial.coeff 0 p
  let c₁ := MvPolynomial.coeff e₀ p
  let c₂ := MvPolynomial.coeff e₁ p
  refine ⟨c₀, c₁, c₂, ?_⟩
  apply MvPolynomial.ext
  intro s
  by_cases hs₀ : s = 0
  · subst s
    simp [c₀, c₁, c₂, e₀, e₁, hzeroe₀, hzeroe₁, he₀₁']
  · by_cases hs₁ : s = e₀
    · subst s
      simp [c₀, c₁, c₂, e₀, e₁, hzeroe₀, hzeroe₁, he₀₁', he₀₁'.symm]
    · by_cases hs₂ : s = e₁
      · subst s
        simp [c₀, c₁, c₂, e₀, e₁, hzeroe₀, hzeroe₁, he₀₁']
      · have hsum : 2 ≤ s 0 + s 1 := by
          by_contra hnot
          have hle : s 0 + s 1 ≤ 1 := by omega
          have hcases :
              (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨
                (s 0 = 0 ∧ s 1 = 1) := by omega
          rcases hcases with h | h | h
          · rcases h with ⟨h₀, h₁⟩
            have hs : s = 0 := by
              ext i
              fin_cases i <;> simpa [h₀, h₁]
            exact (hs₀ hs).elim
          · rcases h with ⟨h₀, h₁⟩
            have hs : s = e₀ := by
              ext i
              fin_cases i <;> simp [e₀, h₀, h₁]
            exact (hs₁ hs).elim
          · rcases h with ⟨h₀, h₁⟩
            have hs : s = e₁ := by
              ext i
              fin_cases i <;> simp [e₁, h₀, h₁]
            exact (hs₂ hs).elim
        have hsupport : 2 ≤ ∑ i ∈ s.support, s i := by
          have heq : (∑ i ∈ s.support, s i) = s.sum (fun _ e => e) := by rfl
          rw [heq, fin2_finsupp_sum]
          exact hsum
        have hcoeff : MvPolynomial.coeff s p = 0 := by
          apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          omega
        simp [c₀, c₁, c₂, e₀, e₁, Ne.symm hs₀, Ne.symm hs₁, Ne.symm hs₂, hcoeff]

theorem no_degree_one_hasFullLineDegree (p : Poly) (hp : p.totalDegree = 1) :
    ¬ HasFullLineDegree p := by
  obtain ⟨c₀, c₁, c₂, hform⟩ := totalDegree_le_one_form p hp.le
  have hA : restrictA p = Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X := by
    rw [hform]
    simp [restrictA, MvPolynomial.eval₂_monomial]
  have hB : restrictB p = Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X := by
    rw [hform]
    simp [restrictB, MvPolynomial.eval₂_monomial]
  intro hfull
  have hAdegree : (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).natDegree = 1 := by
    rw [← hA, hfull.1, hp]
  have hc₁ : c₁ ≠ 0 := by
    intro hz
    rw [hz] at hAdegree
    simp at hAdegree
  have hBdegree : (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X).natDegree = 1 := by
    rw [← hB, hfull.2.1, hp]
  have hc₂ : c₂ ≠ 0 := by
    intro hz
    rw [hz] at hBdegree
    simp at hBdegree
  have hc₁one : c₁ = 1 := by
    rcases zmodTwo_cases c₁ with h | h
    · exact (hc₁ h).elim
    · exact h
  have hc₂one : c₂ = 1 := by
    rcases zmodTwo_cases c₂ with h | h
    · exact (hc₂ h).elim
    · exact h
  have hD : restrictDiag p = Polynomial.C c₀ := by
    rw [hform]
    simp [restrictDiag, hc₁one, hc₂one, MvPolynomial.eval₂_monomial]
    have hXX : (Polynomial.X : Polynomial F) + Polynomial.X = 0 := by
      ext n
      simp [zmodTwo_add_self]
    rw [add_assoc, hXX, add_zero]
  unfold HasFullLineDegree at hfull
  rw [hD] at hfull
  simp [hp] at hfull

theorem eval₂_monomial_natDegree_le (g : Fin 2 → Polynomial F)
    (hg : ∀ i, (g i).natDegree ≤ 1) (s : Fin 2 →₀ ℕ) (c : F) :
    (MvPolynomial.eval₂ Polynomial.C g (MvPolynomial.monomial s c)).natDegree
      ≤ s.sum fun _ e => e := by
  rw [MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod]
  have hprod :
      (∏ i ∈ s.support, g i ^ s i).natDegree ≤
        ∑ i ∈ s.support, s i := by
    calc
      (∏ i ∈ s.support, g i ^ s i).natDegree ≤
          ∑ i ∈ s.support, (g i ^ s i).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i ∈ s.support, s i := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          (g i ^ s i).natDegree ≤ s i * (g i).natDegree :=
            Polynomial.natDegree_pow_le
          _ ≤ s i * 1 := Nat.mul_le_mul_left _ (hg i)
          _ = s i := Nat.mul_one _
  calc
    (Polynomial.C c * ∏ i ∈ s.support, g i ^ s i).natDegree ≤
        (Polynomial.C c).natDegree +
          (∏ i ∈ s.support, g i ^ s i).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i ∈ s.support, s i := by
      exact Nat.add_le_add (by simp) hprod
    _ = s.sum fun _ e => e := by simp [Finsupp.sum]

theorem eval₂_totalDegree_le (g : Fin 2 → Polynomial F)
    (hg : ∀ i, (g i).natDegree ≤ 1) (p : Poly) :
    (MvPolynomial.eval₂ Polynomial.C g p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [MvPolynomial.eval₂_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  exact (eval₂_monomial_natDegree_le g hg s (MvPolynomial.coeff s p)).trans
    (MvPolynomial.le_totalDegree hs)

theorem restrictA_natDegree_le (p : Poly) :
    (restrictA p).natDegree ≤ p.totalDegree := by
  apply eval₂_totalDegree_le
  intro i
  fin_cases i <;> simp

theorem restrictB_natDegree_le (p : Poly) :
    (restrictB p).natDegree ≤ p.totalDegree := by
  apply eval₂_totalDegree_le
  intro i
  fin_cases i <;> simp

theorem restrictDiag_natDegree_le (p : Poly) :
    (restrictDiag p).natDegree ≤ p.totalDegree := by
  apply eval₂_totalDegree_le
  intro i
  fin_cases i <;> simp

theorem eval₂_full_degree_survives_remainder
    (g : Fin 2 → Polynomial F) (hg : ∀ i, (g i).natDegree ≤ 1)
    (p v r : Poly) (B : ℕ) (hdecomp : p = v + r)
    (hpHigh : B < p.totalDegree) (hrBound : r.totalDegree ≤ B)
    (hpLine : (MvPolynomial.eval₂ Polynomial.C g p).natDegree = p.totalDegree) :
    (MvPolynomial.eval₂ Polynomial.C g v).natDegree = v.totalDegree ∧
      v.totalDegree = p.totalDegree := by
  have hvHigh : B < v.totalDegree := by
    by_contra hnot
    have hvBound : v.totalDegree ≤ B := Nat.le_of_not_gt hnot
    have hsum := MvPolynomial.totalDegree_add v r
    rw [← hdecomp] at hsum
    have hle : p.totalDegree ≤ B := hsum.trans (max_le hvBound hrBound)
    omega
  have htotal : p.totalDegree = v.totalDegree := by
    rw [hdecomp]
    exact MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (lt_of_le_of_lt hrBound hvHigh)
  have hlineDecomp :
      MvPolynomial.eval₂ Polynomial.C g p =
        MvPolynomial.eval₂ Polynomial.C g v + MvPolynomial.eval₂ Polynomial.C g r := by
    rw [hdecomp]
    simp
  have hrLine :
      (MvPolynomial.eval₂ Polynomial.C g r).natDegree ≤ B :=
    (eval₂_totalDegree_le g hg r).trans hrBound
  have hvLineHigh : B < (MvPolynomial.eval₂ Polynomial.C g v).natDegree := by
    by_contra hnot
    have hvLineBound : (MvPolynomial.eval₂ Polynomial.C g v).natDegree ≤ B :=
      Nat.le_of_not_gt hnot
    have hsum := Polynomial.natDegree_add_le
      (MvPolynomial.eval₂ Polynomial.C g v) (MvPolynomial.eval₂ Polynomial.C g r)
    rw [← hlineDecomp] at hsum
    have hle : (MvPolynomial.eval₂ Polynomial.C g p).natDegree ≤ B :=
      hsum.trans (max_le hvLineBound hrLine)
    omega
  have hline :
      (MvPolynomial.eval₂ Polynomial.C g p).natDegree =
        (MvPolynomial.eval₂ Polynomial.C g v).natDegree := by
    rw [hlineDecomp]
    exact Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (lt_of_le_of_lt hrLine hvLineHigh)
  constructor
  · calc
      (MvPolynomial.eval₂ Polynomial.C g v).natDegree =
          (MvPolynomial.eval₂ Polynomial.C g p).natDegree := hline.symm
      _ = p.totalDegree := hpLine
      _ = v.totalDegree := htotal
  · exact htotal.symm

theorem hasFullLineDegree_add_low {p v r : Poly} (B : ℕ)
    (hdecomp : p = v + r) (hpHigh : B < p.totalDegree)
    (hrBound : r.totalDegree ≤ B) (hfull : HasFullLineDegree p) :
    HasFullLineDegree v ∧ v.totalDegree = p.totalDegree := by
  have hA := eval₂_full_degree_survives_remainder lineA
    (by intro i; fin_cases i <;> simp [lineA]) p v r B hdecomp hpHigh hrBound (by
      change (restrictA p).natDegree = p.totalDegree
      exact hfull.1)
  have hB := eval₂_full_degree_survives_remainder lineB
    (by intro i; fin_cases i <;> simp [lineB]) p v r B hdecomp hpHigh hrBound (by
      change (restrictB p).natDegree = p.totalDegree
      exact hfull.2.1)
  have hD := eval₂_full_degree_survives_remainder lineDiag
    (by intro i; fin_cases i <;> simp [lineDiag]) p v r B hdecomp hpHigh hrBound (by
      change (restrictDiag p).natDegree = p.totalDegree
      exact hfull.2.2)
  have hA' : (restrictA v).natDegree = v.totalDegree := by
    change (MvPolynomial.eval₂ Polynomial.C lineA v).natDegree = v.totalDegree
    exact hA.1
  have hB' : (restrictB v).natDegree = v.totalDegree := by
    change (MvPolynomial.eval₂ Polynomial.C lineB v).natDegree = v.totalDegree
    exact hB.1
  have hD' : (restrictDiag v).natDegree = v.totalDegree := by
    change (MvPolynomial.eval₂ Polynomial.C lineDiag v).natDegree = v.totalDegree
    exact hD.1
  exact ⟨⟨hA', hB', hD'⟩, hA.2⟩

theorem eval₂_fullDegree_mulFactors (g : Fin 2 → Polynomial F)
    (hg : ∀ i, (g i).natDegree ≤ 1) (p r : Poly)
    (hp : p ≠ 0) (hr : r ≠ 0)
    (hfull : (MvPolynomial.eval₂ Polynomial.C g (p * r)).natDegree =
      (p * r).totalDegree) :
    (MvPolynomial.eval₂ Polynomial.C g p).natDegree = p.totalDegree ∧
      (MvPolynomial.eval₂ Polynomial.C g r).natDegree = r.totalDegree := by
  have htotal := MvPolynomial.totalDegree_mul_of_isDomain hp hr
  have hmulEval : MvPolynomial.eval₂ Polynomial.C g (p * r) =
      MvPolynomial.eval₂ Polynomial.C g p * MvPolynomial.eval₂ Polynomial.C g r := by
    simp
  have hpBound := eval₂_totalDegree_le g hg p
  have hrBound := eval₂_totalDegree_le g hg r
  by_cases hzero : (p * r).totalDegree = 0
  · have hsum : p.totalDegree + r.totalDegree = 0 := by omega
    have hpdeg : p.totalDegree = 0 := by omega
    have hrdeg : r.totalDegree = 0 := by omega
    constructor <;> omega
  · have hpos : 0 < (p * r).totalDegree := Nat.pos_of_ne_zero hzero
    have hprodEval : MvPolynomial.eval₂ Polynomial.C g p *
        MvPolynomial.eval₂ Polynomial.C g r ≠ 0 := by
      intro hz
      have hz' : MvPolynomial.eval₂ Polynomial.C g (p * r) = 0 := by
        rw [hmulEval]
        exact hz
      rw [hz'] at hfull
      simp at hfull
      omega
    have hpLine : MvPolynomial.eval₂ Polynomial.C g p ≠ 0 := by
      intro hz
      apply hprodEval
      simp [hz]
    have hrLine : MvPolynomial.eval₂ Polynomial.C g r ≠ 0 := by
      intro hz
      apply hprodEval
      simp [hz]
    rw [hmulEval, Polynomial.natDegree_mul hpLine hrLine, htotal] at hfull
    constructor <;> omega

theorem hasFullLineDegree_mul_factors {p r : Poly}
    (hp : p ≠ 0) (hr : r ≠ 0)
    (hfull : HasFullLineDegree (p * r)) :
    HasFullLineDegree p ∧ HasFullLineDegree r := by
  have hA := eval₂_fullDegree_mulFactors lineA (by
      intro i
      fin_cases i <;> simp [lineA]) p r hp hr (by
        change (restrictA (p * r)).natDegree = (p * r).totalDegree
        exact hfull.1)
  have hB := eval₂_fullDegree_mulFactors lineB (by
      intro i
      fin_cases i <;> simp [lineB]) p r hp hr (by
        change (restrictB (p * r)).natDegree = (p * r).totalDegree
        exact hfull.2.1)
  have hD := eval₂_fullDegree_mulFactors lineDiag (by
      intro i
      fin_cases i <;> simp [lineDiag]) p r hp hr (by
        change (restrictDiag (p * r)).natDegree = (p * r).totalDegree
        exact hfull.2.2)
  exact ⟨⟨hA.1, hB.1, hD.1⟩, ⟨hA.2, hB.2, hD.2⟩⟩

theorem restrictA_q : restrictA q = Polynomial.X ^ 2 := by
  simp [restrictA, q, a, b]

theorem restrictB_q : restrictB q = Polynomial.X ^ 2 := by
  simp [restrictB, q, a, b]

theorem polynomial_add_self (p : Polynomial F) : p + p = 0 := by
  ext n
  simp [zmodTwo_add_self]

theorem restrictDiag_q : restrictDiag q = Polynomial.X ^ 2 := by
  simp [restrictDiag, q, a, b, pow_two]
  exact polynomial_add_self (Polynomial.X * Polynomial.X)

theorem restrictA_target (k : ℕ) :
    restrictA (q ^ (3 * 2 ^ k)) = Polynomial.X ^ (6 * 2 ^ k) := by
  change MvPolynomial.eval₂ Polynomial.C
    (fun i => if i = 0 then Polynomial.X else 0) (q ^ (3 * 2 ^ k)) = _
  rw [MvPolynomial.eval₂_pow]
  change (restrictA q) ^ (3 * 2 ^ k) = _
  rw [restrictA_q, ← pow_mul]
  congr 1
  omega

theorem restrictB_target (k : ℕ) :
    restrictB (q ^ (3 * 2 ^ k)) = Polynomial.X ^ (6 * 2 ^ k) := by
  change MvPolynomial.eval₂ Polynomial.C
    (fun i => if i = 1 then Polynomial.X else 0) (q ^ (3 * 2 ^ k)) = _
  rw [MvPolynomial.eval₂_pow]
  change (restrictB q) ^ (3 * 2 ^ k) = _
  rw [restrictB_q, ← pow_mul]
  congr 1
  omega

theorem restrictDiag_target (k : ℕ) :
    restrictDiag (q ^ (3 * 2 ^ k)) = Polynomial.X ^ (6 * 2 ^ k) := by
  change MvPolynomial.eval₂ Polynomial.C
    (fun _ => Polynomial.X) (q ^ (3 * 2 ^ k)) = _
  rw [MvPolynomial.eval₂_pow]
  change (restrictDiag q) ^ (3 * 2 ^ k) = _
  rw [restrictDiag_q, ← pow_mul]
  congr 1
  omega

theorem target_has_full_line_degrees (k : ℕ) :
    Polynomial.natDegree (restrictA (q ^ (3 * 2 ^ k))) =
        (q ^ (3 * 2 ^ k)).totalDegree ∧
      Polynomial.natDegree (restrictB (q ^ (3 * 2 ^ k))) =
        (q ^ (3 * 2 ^ k)).totalDegree ∧
      Polynomial.natDegree (restrictDiag (q ^ (3 * 2 ^ k))) =
        (q ^ (3 * 2 ^ k)).totalDegree := by
  rw [restrictA_target, restrictB_target, restrictDiag_target, target_totalDegree]
  simp



theorem target_as_repeated_squares (k : ℕ) :
    q ^ (3 * 2 ^ k) = (q ^ 3) ^ (2 ^ k) := by
  rw [pow_mul]

namespace QuadraticCircuitTrace

theorem multiplicationPrefix_mono {σ : Type*} (gates : ℕ → Gate σ)
    {i j : ℕ} (hij : i ≤ j) :
    multiplicationPrefix gates i ≤ multiplicationPrefix gates j := by
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hx, hmul⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := Finset.mem_range.mp hx
    omega), hmul⟩

theorem multiplicationPrefix_succ {σ : Type*} (gates : ℕ → Gate σ) (i : ℕ) :
    multiplicationPrefix gates (i + 1) =
      multiplicationPrefix gates i +
        if (gates i).isMultiply then 1 else 0 := by
  have hrange : Finset.range (i + 1) = insert i (Finset.range i) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  unfold multiplicationPrefix
  rw [hrange]
  have hnot : i ∉ (Finset.range i).filter (fun j => (gates j).isMultiply) := by simp
  by_cases hm : (gates i).isMultiply
  · simp [Finset.filter_insert, hm, hnot]
  · simp [Finset.filter_insert, hm]

theorem totalDegree_le_pow_multiplications {σ : Type*} (n : ℕ)
    (gates : ℕ → Gate σ) (values : ℕ → MvPolynomial σ F)
    (hvalid : Valid n gates values) {i : ℕ} (hi : i < n) :
    (values i).totalDegree ≤ 2 ^ multiplicationPrefix gates (i + 1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hgi := hvalid i hi
    cases hg : gates i with
    | constant c =>
        rw [hg] at hgi
        rw [hgi]
        simp
    | input x =>
        rw [hg] at hgi
        rw [hgi]
        have hle : 0 ≤ multiplicationPrefix gates (i + 1) := Nat.zero_le _
        exact le_trans (by simp) (Nat.pow_le_pow_right (by omega) hle)
    | add j l =>
        rw [hg] at hgi
        rcases hgi with ⟨hji, hli, hv⟩
        have hj := ih j hji (by omega : j < n)
        have hl := ih l hli (by omega : l < n)
        have hjc : multiplicationPrefix gates (j + 1) ≤ multiplicationPrefix gates i :=
          multiplicationPrefix_mono gates (Nat.succ_le_of_lt hji)
        have hlc : multiplicationPrefix gates (l + 1) ≤ multiplicationPrefix gates i :=
          multiplicationPrefix_mono gates (Nat.succ_le_of_lt hli)
        have hcount : multiplicationPrefix gates (i + 1) = multiplicationPrefix gates i := by
          rw [multiplicationPrefix_succ, hg]
          simp [Gate.isMultiply]
        rw [hv, hcount]
        calc
          (values j + values l).totalDegree ≤
              max (values j).totalDegree (values l).totalDegree :=
            MvPolynomial.totalDegree_add _ _
          _ ≤ 2 ^ multiplicationPrefix gates i :=
            max_le
              (hj.trans (Nat.pow_le_pow_right (by omega) hjc))
              (hl.trans (Nat.pow_le_pow_right (by omega) hlc))
    | scale c j =>
        rw [hg] at hgi
        rcases hgi with ⟨hji, hv⟩
        have hj := ih j hji (by omega : j < n)
        have hjc : multiplicationPrefix gates (j + 1) ≤ multiplicationPrefix gates i :=
          multiplicationPrefix_mono gates (Nat.succ_le_of_lt hji)
        have hcount : multiplicationPrefix gates (i + 1) = multiplicationPrefix gates i := by
          rw [multiplicationPrefix_succ, hg]
          simp [Gate.isMultiply]
        rw [hv, hcount]
        calc
          (MvPolynomial.C c * values j).totalDegree ≤
              (MvPolynomial.C c).totalDegree + (values j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ = (values j).totalDegree := by simp
          _ ≤ 2 ^ multiplicationPrefix gates i :=
            hj.trans (Nat.pow_le_pow_right (by omega) hjc)
    | multiply j l =>
        rw [hg] at hgi
        rcases hgi with ⟨hji, hli, hv⟩
        have hj := ih j hji (by omega : j < n)
        have hl := ih l hli (by omega : l < n)
        have hjc : multiplicationPrefix gates (j + 1) ≤ multiplicationPrefix gates i :=
          multiplicationPrefix_mono gates (Nat.succ_le_of_lt hji)
        have hlc : multiplicationPrefix gates (l + 1) ≤ multiplicationPrefix gates i :=
          multiplicationPrefix_mono gates (Nat.succ_le_of_lt hli)
        have hcount : multiplicationPrefix gates (i + 1) =
            multiplicationPrefix gates i + 1 := by
          rw [multiplicationPrefix_succ, hg]
          simp [Gate.isMultiply]
        rw [hv, hcount]
        calc
          (values j * values l).totalDegree ≤
              (values j).totalDegree + (values l).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ 2 ^ multiplicationPrefix gates i + 2 ^ multiplicationPrefix gates i :=
            Nat.add_le_add
              (hj.trans (Nat.pow_le_pow_right (by omega) hjc))
              (hl.trans (Nat.pow_le_pow_right (by omega) hlc))
          _ = 2 ^ (multiplicationPrefix gates i + 1) := by
            rw [pow_succ]
            omega

theorem totalDegree_le_pow_totalMultiplications {σ : Type*} (n : ℕ)
    (gates : ℕ → Gate σ) (values : ℕ → MvPolynomial σ F)
    (hvalid : Valid n gates values) {i : ℕ} (hi : i < n) :
    (values i).totalDegree ≤ 2 ^ multiplicationPrefix gates n := by
  have hlocal := totalDegree_le_pow_multiplications n gates values hvalid hi
  have hcounts : multiplicationPrefix gates (i + 1) ≤ multiplicationPrefix gates n :=
    multiplicationPrefix_mono gates (by omega)
  exact hlocal.trans (Nat.pow_le_pow_right (by omega) hcounts)

theorem allLineRestrictions_le_sharedPrefix (n : ℕ)
    (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly)
    (hvalid : Valid n gates values) {i : ℕ} (hi : i < n) :
    (restrictA (values i)).natDegree ≤
        2 ^ multiplicationPrefix gates (i + 1) ∧
      (restrictB (values i)).natDegree ≤
        2 ^ multiplicationPrefix gates (i + 1) ∧
      (restrictDiag (values i)).natDegree ≤
        2 ^ multiplicationPrefix gates (i + 1) := by
  have hdegree := totalDegree_le_pow_multiplications n gates values hvalid hi
  exact ⟨(restrictA_natDegree_le (values i)).trans hdegree,
    (restrictB_natDegree_le (values i)).trans hdegree,
    (restrictDiag_natDegree_le (values i)).trans hdegree⟩

theorem lastMultiply_decomposition {σ : Type*} (n j : ℕ)
    (gates : ℕ → Gate σ) (values : ℕ → MvPolynomial σ F)
    (hvalid : Valid n gates values) (_hj : j < n)
    (hgate : ∃ l r, gates j = .multiply l r)
    (hprefix : multiplicationPrefix gates (j + 1) = multiplicationPrefix gates n)
    (hafter : ∀ i, j < i → i < n → ∀ l r, gates i ≠ .multiply l r) :
    ∀ i, i < n →
      ∃ c : F, ∃ h : MvPolynomial σ F,
        values i = MvPolynomial.C c * values j + h ∧
        h.totalDegree ≤ 2 ^ (multiplicationPrefix gates n - 1) := by
  obtain ⟨l₀, r₀, hgate⟩ := hgate
  have hstep : multiplicationPrefix gates (j + 1) = multiplicationPrefix gates j + 1 := by
    rw [multiplicationPrefix_succ, hgate]
    simp [Gate.isMultiply]
  have hcount : multiplicationPrefix gates j + 1 = multiplicationPrefix gates n := by
    omega
  have hbaseCount : multiplicationPrefix gates j = multiplicationPrefix gates n - 1 := by
    omega
  have hB : 1 ≤ 2 ^ (multiplicationPrefix gates n - 1) := by
    induction multiplicationPrefix gates n - 1 with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        nlinarith
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hilow : i < j
    · have hdeg := totalDegree_le_pow_multiplications n gates values hvalid hi
      have hcounti : multiplicationPrefix gates (i + 1) ≤ multiplicationPrefix gates j :=
        multiplicationPrefix_mono gates (by omega)
      refine ⟨0, values i, ?_, ?_⟩
      · simp
      · calc
          (values i).totalDegree ≤ 2 ^ multiplicationPrefix gates (i + 1) := hdeg
          _ ≤ 2 ^ multiplicationPrefix gates j :=
            Nat.pow_le_pow_right (by omega) hcounti
          _ = 2 ^ (multiplicationPrefix gates n - 1) := by rw [hbaseCount]
    · by_cases hieq : i = j
      · subst i
        refine ⟨1, 0, ?_, ?_⟩
        · simp
        · simp
      · have hjlt : j < i := by omega
        have hgi := hvalid i hi
        cases hg : gates i with
        | constant c =>
            rw [hg] at hgi
            refine ⟨0, values i, ?_, ?_⟩
            · simp
            · rw [hgi]
              simp
        | input x =>
            rw [hg] at hgi
            refine ⟨0, values i, ?_, ?_⟩
            · simp
            · rw [hgi]
              simp
              exact hB
        | add l r =>
            rw [hg] at hgi
            rcases hgi with ⟨hl, hr, hv⟩
            obtain ⟨c₁, h₁, hv₁, hd₁⟩ := ih l hl (by omega)
            obtain ⟨c₂, h₂, hv₂, hd₂⟩ := ih r hr (by omega)
            refine ⟨c₁ + c₂, h₁ + h₂, ?_, ?_⟩
            · rw [hv, hv₁, hv₂]
              simp [map_add]
              ring
            · exact (MvPolynomial.totalDegree_add _ _).trans (max_le hd₁ hd₂)
        | scale c l =>
            rw [hg] at hgi
            rcases hgi with ⟨hl, hv⟩
            obtain ⟨c₁, h₁, hv₁, hd₁⟩ := ih l hl (by omega)
            refine ⟨c * c₁, MvPolynomial.C c * h₁, ?_, ?_⟩
            · rw [hv, hv₁]
              simp [map_mul]
              ring
            · calc
                (MvPolynomial.C c * h₁).totalDegree ≤
                    (MvPolynomial.C c).totalDegree + h₁.totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
                _ = h₁.totalDegree := by simp
                _ ≤ 2 ^ (multiplicationPrefix gates n - 1) := hd₁
        | multiply l r =>
            have hbad := hafter i hjlt hi l r
            exact False.elim (hbad hg)

theorem exists_lastMultiply {σ : Type*} (n : ℕ) (gates : ℕ → Gate σ)
    (hm : 0 < multiplicationPrefix gates n) :
    ∃ j, j < n ∧ (gates j).isMultiply = true ∧
      multiplicationPrefix gates (j + 1) = multiplicationPrefix gates n ∧
      (∀ i, j < i → i < n → ∀ l r, gates i ≠ .multiply l r) := by
  let S := (Finset.range n).filter fun i => (gates i).isMultiply
  have hS : S.Nonempty := Finset.card_pos.mp hm
  let j := S.max' hS
  have hjS : j ∈ S := Finset.max'_mem S hS
  have hjmax : ∀ i, i ∈ S → i ≤ j := fun i hi => Finset.le_max' S i hi
  have hjn : j < n := by
    have hmem := (Finset.mem_filter.mp hjS).1
    simpa [S] using hmem
  have hjmul : (gates j).isMultiply = true := (Finset.mem_filter.mp hjS).2
  have hset : (Finset.range n).filter (fun i => (gates i).isMultiply) =
      (Finset.range (j + 1)).filter (fun i => (gates i).isMultiply) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hin, hmul⟩
      have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hmul⟩
      have hle := hjmax i himem
      exact ⟨by omega, hmul⟩
    · rintro ⟨hin, hmul⟩
      exact ⟨by omega, hmul⟩
  have hprefix : multiplicationPrefix gates (j + 1) = multiplicationPrefix gates n := by
    unfold multiplicationPrefix
    rw [hset]
  refine ⟨j, hjn, hjmul, hprefix, ?_⟩
  intro i hji hin l r hmul
  have himul : (gates i).isMultiply = true := by
    rw [hmul]
    rfl
  have himem : i ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hin, himul⟩
  have hij := hjmax i himem
  omega


theorem lastMultiply_high_output {σ : Type*} (n j i : ℕ)
    (gates : ℕ → Gate σ) (values : ℕ → MvPolynomial σ F)
    (hvalid : Valid n gates values) (hj : j < n) (hi : i < n)
    (hgate : ∃ l r, gates j = .multiply l r)
    (hprefix : multiplicationPrefix gates (j + 1) = multiplicationPrefix gates n)
    (hafter : ∀ t, j < t → t < n → ∀ l r, gates t ≠ .multiply l r)
    (hhigh : 2 ^ (multiplicationPrefix gates n - 1) < (values i).totalDegree) :
    ∃ h : MvPolynomial σ F,
      values i = MvPolynomial.C 1 * values j + h ∧
      h.totalDegree ≤ 2 ^ (multiplicationPrefix gates n - 1) := by
  obtain ⟨c, h, hv, hh⟩ := lastMultiply_decomposition
    n j gates values hvalid hj hgate hprefix hafter i hi
  have hc : c ≠ 0 := by
    intro hz
    subst c
    rw [show values i = h by simpa using hv] at hhigh
    omega
  rcases zmodTwo_cases c with hc0 | hc1
  · exact (hc hc0).elim
  · subst c
    exact ⟨h, hv, hh⟩

theorem any_valid_trace_high_output_lastMultiply {σ : Type*} (n i : ℕ)
    (gates : ℕ → Gate σ) (values : ℕ → MvPolynomial σ F)
    (hvalid : Valid n gates values) (hi : i < n)
    (hm : 0 < multiplicationPrefix gates n)
    (hhigh : 2 ^ (multiplicationPrefix gates n - 1) < (values i).totalDegree) :
    ∃ j h, j < n ∧ (gates j).isMultiply = true ∧
      values i = MvPolynomial.C 1 * values j + h ∧
      h.totalDegree ≤ 2 ^ (multiplicationPrefix gates n - 1) := by
  obtain ⟨j, hj, hjmul, hprefix, hafter⟩ :=
    exists_lastMultiply n gates hm
  have hgate : ∃ l r, gates j = .multiply l r := by
    cases hg : gates j with
    | constant c => simp [Gate.isMultiply, hg] at hjmul
    | input x => simp [Gate.isMultiply, hg] at hjmul
    | add l r => simp [Gate.isMultiply, hg] at hjmul
    | scale c l => simp [Gate.isMultiply, hg] at hjmul
    | multiply l r => exact ⟨l, r, rfl⟩
  obtain ⟨h, hv, hh⟩ := lastMultiply_high_output
    n j i gates values hvalid hj hi hgate hprefix hafter hhigh
  exact ⟨j, h, hj, hjmul, hv, hh⟩

theorem hasFullLineDegree_bound_by_multiplications (m : ℕ) :
    ∀ n (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly),
      multiplicationPrefix gates n = m →
      Valid n gates values →
      ∀ i, i < n → HasFullLineDegree (values i) →
        (values i).totalDegree ≤ fullLineBound m := by
  induction m with
  | zero =>
      intro n gates values hcount hvalid i hi hfull
      have hdegree := totalDegree_le_pow_totalMultiplications n gates values hvalid hi
      rw [hcount] at hdegree
      simp at hdegree
      by_cases heq : (values i).totalDegree = 1
      · exact False.elim ((no_degree_one_hasFullLineDegree (values i) heq) hfull)
      · have hz : (values i).totalDegree = 0 := by omega
        simp [fullLineBound, hz]
  | succ m ih =>
      intro n gates values hcount hvalid i hi hfull
      have hsmall : (values i).totalDegree ≤ 2 ^ m ∨
          2 ^ m < (values i).totalDegree := le_or_gt _ _
      rcases hsmall with hsmall | hhigh
      · simpa [fullLineBound] using hsmall
      · have hmpos : 0 < multiplicationPrefix gates n := by omega
        obtain ⟨j, hj, hjmul, hprefix, hafter⟩ :=
          exists_lastMultiply n gates hmpos
        have hgate : ∃ l r, gates j = .multiply l r := by
          cases hg : gates j with
          | constant c => simp [Gate.isMultiply, hg] at hjmul
          | input x => simp [Gate.isMultiply, hg] at hjmul
          | add l r => simp [Gate.isMultiply, hg] at hjmul
          | scale c l => simp [Gate.isMultiply, hg] at hjmul
          | multiply l r => exact ⟨l, r, rfl⟩
        have hhigh' : 2 ^ (multiplicationPrefix gates n - 1) <
            (values i).totalDegree := by
          simpa [hcount] using hhigh
        obtain ⟨h, hv, hh⟩ := lastMultiply_high_output
          n j i gates values hvalid hj hi hgate hprefix hafter hhigh'
        have hdecomp : values i = values j + h := by simpa using hv
        have hh' : h.totalDegree ≤ 2 ^ m := by simpa [hcount] using hh
        have hcarry := hasFullLineDegree_add_low (2 ^ m)
          hdecomp hhigh hh' hfull
        have hfullJ : HasFullLineDegree (values j) := hcarry.1
        have hdegreeJ : (values j).totalDegree = (values i).totalDegree := hcarry.2
        obtain ⟨l, r, hgj⟩ := hgate
        have hvalidJ := hvalid j hj
        rw [hgj] at hvalidJ
        rcases hvalidJ with ⟨hl, hr, hvj⟩
        have hvalueJne : values j ≠ 0 := by
          intro hz
          have hdegzero : (values j).totalDegree = 0 := by simp [hz]
          omega
        have hlne : values l ≠ 0 := by
          intro hz
          apply hvalueJne
          calc
            values j = values l * values r := hvj
            _ = 0 := by simp [hz]
        have hrne : values r ≠ 0 := by
          intro hz
          apply hvalueJne
          calc
            values j = values l * values r := hvj
            _ = 0 := by simp [hz]
        have hfullProduct : HasFullLineDegree (values l * values r) := by
          rw [← hvj]
          exact hfullJ
        obtain ⟨hfullL, hfullR⟩ :=
          hasFullLineDegree_mul_factors hlne hrne hfullProduct
        have hstep : multiplicationPrefix gates (j + 1) =
            multiplicationPrefix gates j + 1 := by
          rw [multiplicationPrefix_succ, hgj]
          simp [Gate.isMultiply]
        have hcountJ : multiplicationPrefix gates j = m := by
          have hcountJs : multiplicationPrefix gates j + 1 = m + 1 := by
            calc
              multiplicationPrefix gates j + 1 =
                  multiplicationPrefix gates (j + 1) := by rw [hstep]
              _ = multiplicationPrefix gates n := hprefix
              _ = m + 1 := hcount
          omega
        have hvalidPrefix : Valid j gates values := by
          intro t ht
          exact hvalid t (lt_trans ht hj)
        have hdegreeL := ih j gates values hcountJ hvalidPrefix l hl hfullL
        have hdegreeR := ih j gates values hcountJ hvalidPrefix r hr hfullR
        have hproductDegree :
            (values i).totalDegree =
              (values l).totalDegree + (values r).totalDegree := by
          calc
            (values i).totalDegree = (values j).totalDegree := hdegreeJ.symm
            _ = (values l * values r).totalDegree := by rw [hvj]
            _ = (values l).totalDegree + (values r).totalDegree :=
              MvPolynomial.totalDegree_mul_of_isDomain hlne hrne
        have hdouble : 2 * fullLineBound m ≤ fullLineBound (m + 1) := by
          cases m with
          | zero => simp [fullLineBound]
          | succ m =>
              change 2 * 2 ^ m ≤ 2 ^ (m + 1)
              rw [pow_succ]
              omega
        have hbound : (values i).totalDegree ≤ fullLineBound (m + 1) := by
          calc
            (values i).totalDegree =
                (values l).totalDegree + (values r).totalDegree := hproductDegree
            _ ≤ fullLineBound m + fullLineBound m :=
              Nat.add_le_add hdegreeL hdegreeR
            _ = 2 * fullLineBound m := by omega
            _ ≤ fullLineBound (m + 1) := hdouble
        have hhighBound : fullLineBound (m + 1) < (values i).totalDegree := by
          simpa [fullLineBound] using hhigh
        omega

theorem k_plus_three_target_lastMultiply {k n : ℕ}
    (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) (i : ℕ)
    (hvalid : Valid n gates values) (hi : i < n)
    (htarget : values i = q ^ (3 * 2 ^ k))
    (hcount : multiplicationPrefix gates n = k + 3) :
    ∃ j h, j < n ∧ (gates j).isMultiply = true ∧
      values i = MvPolynomial.C 1 * values j + h ∧
      h.totalDegree ≤ 2 ^ (k + 2) := by
  have hhigh : 2 ^ (multiplicationPrefix gates n - 1) < (values i).totalDegree := by
    rw [hcount, show k + 3 - 1 = k + 2 by omega, htarget]
    rw [target_totalDegree]
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
    nlinarith [Nat.two_pow_pos k]
  obtain ⟨j, h, hj, hjmul, hv, hh⟩ :=
    any_valid_trace_high_output_lastMultiply n i gates values hvalid hi
      (by rw [hcount]; omega) hhigh
  refine ⟨j, h, hj, hjmul, hv, ?_⟩
  simpa [hcount] using hh

theorem k_plus_three_lastMultiply_fullLineDegrees {k n : ℕ}
    (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) (i : ℕ)
    (hvalid : Valid n gates values) (hi : i < n)
    (htarget : values i = q ^ (3 * 2 ^ k))
    (hcount : multiplicationPrefix gates n = k + 3) :
    ∃ j h, j < n ∧ (gates j).isMultiply = true ∧
      values i = MvPolynomial.C 1 * values j + h ∧
      h.totalDegree ≤ 2 ^ (k + 2) ∧
      (values j).totalDegree = 6 * 2 ^ k ∧
      (restrictA (values j)).natDegree = (values j).totalDegree ∧
      (restrictB (values j)).natDegree = (values j).totalDegree ∧
      (restrictDiag (values j)).natDegree = (values j).totalDegree := by
  obtain ⟨j, h, hj, hjmul, hv, hh⟩ :=
    k_plus_three_target_lastMultiply gates values i hvalid hi htarget hcount
  have hhigh : 2 ^ (k + 2) < (values i).totalDegree := by
    rw [htarget, target_totalDegree]
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
    nlinarith [Nat.two_pow_pos k]
  have hpdeg : (values i).totalDegree = 6 * 2 ^ k := by
    rw [htarget, target_totalDegree]
  let ga : Fin 2 → Polynomial F := fun x => if x = 0 then Polynomial.X else 0
  let gb : Fin 2 → Polynomial F := fun x => if x = 1 then Polynomial.X else 0
  let gd : Fin 2 → Polynomial F := fun _ => Polynomial.X
  have hga : ∀ x, (ga x).natDegree ≤ 1 := by
    intro x
    fin_cases x <;> simp [ga]
  have hgb : ∀ x, (gb x).natDegree ≤ 1 := by
    intro x
    fin_cases x <;> simp [gb]
  have hgd : ∀ x, (gd x).natDegree ≤ 1 := by
    intro x
    fin_cases x <;> simp [gd]
  have hAline : (MvPolynomial.eval₂ Polynomial.C ga (values i)).natDegree =
      (values i).totalDegree := by
    change (restrictA (values i)).natDegree = (values i).totalDegree
    rw [htarget]
    exact (target_has_full_line_degrees k).1
  have hBline : (MvPolynomial.eval₂ Polynomial.C gb (values i)).natDegree =
      (values i).totalDegree := by
    change (restrictB (values i)).natDegree = (values i).totalDegree
    rw [htarget]
    exact (target_has_full_line_degrees k).2.1
  have hDline : (MvPolynomial.eval₂ Polynomial.C gd (values i)).natDegree =
      (values i).totalDegree := by
    change (restrictDiag (values i)).natDegree = (values i).totalDegree
    rw [htarget]
    exact (target_has_full_line_degrees k).2.2
  have hdecomp : values i = values j + h := by
    simpa using hv
  have hA := eval₂_full_degree_survives_remainder ga hga
    (values i) (values j) h (2 ^ (k + 2)) hdecomp hhigh hh hAline
  have hB := eval₂_full_degree_survives_remainder gb hgb
    (values i) (values j) h (2 ^ (k + 2)) hdecomp hhigh hh hBline
  have hD := eval₂_full_degree_survives_remainder gd hgd
    (values i) (values j) h (2 ^ (k + 2)) hdecomp hhigh hh hDline
  refine ⟨j, h, hj, hjmul, hv, hh, ?_, ?_, ?_, ?_⟩
  · rw [hA.2, hpdeg]
  · simpa [restrictA, ga] using hA.1
  · simpa [restrictB, gb] using hB.1
  · simpa [restrictDiag, gd] using hD.1

theorem any_valid_trace_needs_k_plus_three (k n : ℕ)
    (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) (i : ℕ)
    (hvalid : Valid n gates values) (hi : i < n)
    (htarget : values i = q ^ (3 * 2 ^ k)) :
    k + 3 ≤ multiplicationPrefix gates n := by
  by_contra hnot
  have hdegree := totalDegree_le_pow_totalMultiplications n gates values hvalid hi
  rw [htarget] at hdegree
  have hcount : multiplicationPrefix gates n ≤ k + 2 := by omega
  have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hcount
  have hstrict : 2 ^ (k + 2) < 6 * 2 ^ k := by
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
    nlinarith [Nat.two_pow_pos k]
  have htargetDegree := NormPower.target_degree_lower_bound k
  omega

theorem any_valid_trace_needs_k_plus_four (k n : ℕ)
    (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) (i : ℕ)
    (hvalid : Valid n gates values) (hi : i < n)
    (htarget : values i = q ^ (3 * 2 ^ k)) :
    k + 4 ≤ multiplicationPrefix gates n := by
  by_contra hnot
  have hmin := any_valid_trace_needs_k_plus_three k n gates values i hvalid hi htarget
  have hcount : multiplicationPrefix gates n = k + 3 := by omega
  have hfull : HasFullLineDegree (values i) := by
    unfold HasFullLineDegree
    simpa [htarget] using target_has_full_line_degrees k
  have hbound := hasFullLineDegree_bound_by_multiplications
    (k + 3) n gates values hcount hvalid i hi hfull
  rw [htarget, target_totalDegree] at hbound
  have hbound' : 6 * 2 ^ k ≤ 2 ^ (k + 2) := by
    simpa [fullLineBound] using hbound
  have hstrict : 2 ^ (k + 2) < 6 * 2 ^ k := by
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
    nlinarith [Nat.two_pow_pos k]
  omega

def repeatedSquare : ℕ → Poly
  | 0 => q ^ 3
  | n + 1 => (repeatedSquare n) ^ 2

def gateAt : ℕ → Gate (Fin 2)
  | 0 => .input 0
  | 1 => .input 1
  | 2 => .add 0 1
  | 3 => .multiply 2 2
  | 4 => .multiply 0 1
  | 5 => .add 3 4
  | 6 => .multiply 5 5
  | 7 => .multiply 6 5
  | n + 8 => .multiply (n + 7) (n + 7)

def valueAt : ℕ → Poly
  | 0 => a
  | 1 => b
  | 2 => a + b
  | 3 => (a + b) ^ 2
  | 4 => a * b
  | 5 => q
  | 6 => q ^ 2
  | 7 => q ^ 3
  | n + 8 => repeatedSquare (n + 1)

theorem repeatedSquare_closed (n : ℕ) :
    repeatedSquare n = (q ^ 3) ^ (2 ^ n) := by
  induction n with
  | zero => simp [repeatedSquare]
  | succ n ih =>
      calc
        repeatedSquare (n + 1) = ((q ^ 3) ^ (2 ^ n)) ^ 2 := by
          rw [repeatedSquare, ih]
        _ = (q ^ 3) ^ (2 ^ n * 2) := by rw [← pow_mul]
        _ = (q ^ 3) ^ (2 ^ (n + 1)) := by
          congr 1

theorem valueAt_tail (j : ℕ) : valueAt (j + 7) = repeatedSquare j := by
  cases j with
  | zero => simp [valueAt, repeatedSquare]
  | succ j => simp [valueAt]

theorem traceValid (k : ℕ) : Valid (k + 8) gateAt valueAt := by
  intro i hi
  by_cases hsmall : i < 8
  · interval_cases i <;>
      simp_all [gateAt, valueAt, q_eq_two_product_expression,
        qFromTwoProducts, a, b, pow_succ, mul_comm]
  · have hlarge : 8 ≤ i := by omega
    obtain ⟨j, hj⟩ : ∃ j, i = j + 8 := by
      refine ⟨i - 8, ?_⟩
      omega
    subst i
    change (j + 7 < j + 8 ∧ j + 7 < j + 8 ∧
      valueAt (j + 8) = valueAt (j + 7) * valueAt (j + 7))
    constructor
    · omega
    constructor
    · omega
    change repeatedSquare (j + 1) = valueAt (j + 7) * valueAt (j + 7)
    rw [valueAt_tail]
    simp [repeatedSquare, pow_two]

theorem traceOutput (k : ℕ) : valueAt (k + 7) = q ^ (3 * 2 ^ k) := by
  cases k with
  | zero => simp [valueAt]
  | succ k =>
      rw [valueAt_tail, repeatedSquare_closed, target_as_repeated_squares]

def tailMultiplicationIndices : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => insert (k + 8) (tailMultiplicationIndices k)

theorem mem_tailMultiplicationIndices (i k : ℕ) :
    i ∈ tailMultiplicationIndices k ↔ 8 ≤ i ∧ i < k + 8 := by
  induction k with
  | zero => simp [tailMultiplicationIndices]
  | succ k ih =>
      simp [tailMultiplicationIndices, ih]
      omega

theorem tailMultiplicationIndices_card (k : ℕ) :
    (tailMultiplicationIndices k).card = k := by
  induction k with
  | zero => simp [tailMultiplicationIndices]
  | succ k ih =>
      have hnot : k + 8 ∉ tailMultiplicationIndices k := by
        rw [mem_tailMultiplicationIndices]
        omega
      simp [tailMultiplicationIndices, hnot, ih]

def multiplicationIndices (k : ℕ) : Finset ℕ :=
  ({3, 4, 6, 7} : Finset ℕ) ∪ tailMultiplicationIndices k

theorem isMultiplyAt_iff (i : ℕ) :
    (gateAt i).isMultiply = true ↔ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ 8 ≤ i := by
  by_cases h : i < 8
  · interval_cases i <;> simp [gateAt, Gate.isMultiply]
  · have hi : 8 ≤ i := by omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 8 := by
      refine ⟨i - 8, ?_⟩
      omega
    simp [gateAt, Gate.isMultiply]

theorem multiplicationIndices_eq (k : ℕ) :
    (Finset.range (k + 8)).filter (fun i => (gateAt i).isMultiply) =
      multiplicationIndices k := by
  ext i
  simp [multiplicationIndices, mem_tailMultiplicationIndices, isMultiplyAt_iff]
  omega

theorem multiplicationIndices_card (k : ℕ) :
    (multiplicationIndices k).card = k + 4 := by
  have hdisj : Disjoint ({3, 4, 6, 7} : Finset ℕ) (tailMultiplicationIndices k) := by
    apply Finset.disjoint_left.mpr
    intro i hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
    rw [mem_tailMultiplicationIndices] at hi2
    omega
  rw [multiplicationIndices, Finset.card_union_of_disjoint hdisj,
    tailMultiplicationIndices_card]
  simp
  omega

/-- The DAG uses nodes 0–7 as the shared prefix and adds one square node for
    each natural number `j < k`. -/
theorem shared_dag_upper_bound (k : ℕ) :
    Valid (k + 8) gateAt valueAt ∧
      valueAt (k + 7) = q ^ (3 * 2 ^ k) ∧
      (multiplicationIndices k).card = k + 4 :=
  ⟨traceValid k, traceOutput k, multiplicationIndices_card k⟩

theorem exact_minimum_multiplication_count (k : ℕ) :
    (∀ n (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) i,
      Valid n gates values → i < n →
      values i = q ^ (3 * 2 ^ k) →
      k + 4 ≤ multiplicationPrefix gates n) ∧
    (∃ (n : ℕ) (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) (i : ℕ),
      Valid n gates values ∧ i < n ∧
      values i = q ^ (3 * 2 ^ k) ∧
      multiplicationPrefix gates n = k + 4) := by
  constructor
  · intro n gates values i hvalid hi htarget
    exact any_valid_trace_needs_k_plus_four k n gates values i hvalid hi htarget
  · have hcount : multiplicationPrefix gateAt (k + 8) = k + 4 := by
      unfold multiplicationPrefix
      rw [multiplicationIndices_eq, multiplicationIndices_card]
    exact ⟨k + 8, gateAt, valueAt, k + 7,
      traceValid k, by omega, traceOutput k, hcount⟩

theorem shared_dag_degree_bound (k : ℕ) :
    (valueAt (k + 7)).totalDegree ≤ 2 ^ (k + 4) := by
  have hdeg := totalDegree_le_pow_totalMultiplications
    (k + 8) gateAt valueAt (traceValid k) (by omega : k + 7 < k + 8)
  have hcount : multiplicationPrefix gateAt (k + 8) = k + 4 := by
    unfold multiplicationPrefix
    rw [multiplicationIndices_eq, multiplicationIndices_card]
  simpa [hcount] using hdeg

end QuadraticCircuitTrace

/-!
The circuit model uses ordinary `MvPolynomial (Fin 2) (ZMod 2)` values, not a
Boolean quotient, and charges each binary multiplication (including squaring)
while addition and scalar operations are free. The explicit `gateAt`/`valueAt`
trace is a shared DAG: it builds `q`, `q^2`, `q^3`, then repeatedly squares
`q^(3*2^j)`. The exact theorem packages this witness together with a lower
bound for every valid DAG computing the target.

The lower bound uses degree growth over shared prefixes, generic substitution
degree bounds, and preservation of full degree under a lower-degree remainder.
A full-degree product on the three restrictions (`a`, `b`, and `a+b`) forces
both nonzero factors to have full degree on all three. Induction on the number
of multiplication gates then bounds any such full-line polynomial by
`fullLineBound`; the zero-gate affine case is handled by its three restricted
linear coefficients, which cannot all be nonzero over `F₂`. For `k+3` gates
this bound is `2^(k+2)`, below the target degree `6*2^k`, yielding the strict
lower bound `k+4`. The argument works for shared DAGs and does not assume an
unproved factorization lemma.
-/

#print axioms q_eq_two_product_expression
#print axioms q_degreeOf_a
#print axioms q_isHomogeneous
#print axioms target_totalDegree
#print axioms target_degree_lower_bound
#print axioms target_has_full_line_degrees
#print axioms eval₂_monomial_natDegree_le
#print axioms eval₂_totalDegree_le
#print axioms restrictA_natDegree_le
#print axioms restrictB_natDegree_le
#print axioms restrictDiag_natDegree_le
#print axioms eval₂_full_degree_survives_remainder
#print axioms totalDegree_le_one_form
#print axioms no_degree_one_hasFullLineDegree
#print axioms eval₂_fullDegree_mulFactors
#print axioms hasFullLineDegree_mul_factors

#print axioms q_pow_no_linear_divisor
#print axioms target_as_repeated_squares
#print axioms QuadraticCircuitTrace.shared_dag_upper_bound
#print axioms QuadraticCircuitTrace.totalDegree_le_pow_multiplications
#print axioms QuadraticCircuitTrace.allLineRestrictions_le_sharedPrefix
#print axioms QuadraticCircuitTrace.hasFullLineDegree_bound_by_multiplications
#print axioms QuadraticCircuitTrace.lastMultiply_decomposition
#print axioms QuadraticCircuitTrace.exists_lastMultiply
#print axioms QuadraticCircuitTrace.lastMultiply_high_output
#print axioms QuadraticCircuitTrace.any_valid_trace_high_output_lastMultiply
#print axioms QuadraticCircuitTrace.k_plus_three_target_lastMultiply
#print axioms QuadraticCircuitTrace.k_plus_three_lastMultiply_fullLineDegrees
#print axioms QuadraticCircuitTrace.any_valid_trace_needs_k_plus_three
#print axioms QuadraticCircuitTrace.any_valid_trace_needs_k_plus_four
#print axioms QuadraticCircuitTrace.shared_dag_degree_bound
#print axioms QuadraticCircuitTrace.exact_minimum_multiplication_count

end

end NormPower

open Definitions.Def_P06NormPowerDAG

/-- Exact minimum multiplication count for the target powers in the shared-DAG
model, with a matching constructive witness. -/
theorem solution (k : ℕ) :
    (∀ n (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) i,
      P06NormPowerDAG n gates values → i < n →
      values i = q ^ (3 * 2 ^ k) →
      k + 4 ≤ multiplicationCount gates n) ∧
    (∃ (n : ℕ) (gates : ℕ → Gate (Fin 2)) (values : ℕ → Poly) (i : ℕ),
      P06NormPowerDAG n gates values ∧ i < n ∧
      values i = q ^ (3 * 2 ^ k) ∧
      multiplicationCount gates n = k + 4) := by
  simpa [P06NormPowerDAG, multiplicationCount] using
    NormPower.QuadraticCircuitTrace.exact_minimum_multiplication_count k

#print axioms solution
