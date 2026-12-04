-- Prove2me | solution 1 for MinModulusMission.canonical_cube_root_trace_moments_force_full_torus
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-22T22:52:47.683924+00:00
-- url     : https://prove2.me/submissions/76975660-8921-4702-8848-8f2371663b77

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Reciprocal-product weights impose an extra restriction absent from arbitrary
interpolation models. On the cube-root torus, inversion stability and the
canonical low-degree moments force the entire torus. This is not a general
cyclic min-modulus bound. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical CharTwo

namespace CanonicalTraceGF4
variable {K : Type*} [Field K] [CharP K 2]
abbrev Torus (m : ℕ) := Fin m → ZMod 3

def character (ψ : AddChar (ZMod 3) K) {m : ℕ} (b x : Torus m) : K :=
  ∏ i, ψ (x i*b i)

def moment (ψ : AddChar (ZMod 3) K) {m : ℕ} (S : Finset (Torus m)) (b : Torus m) : K :=
  ∑ x ∈ S, character ψ b x

def exponent {m : ℕ} (b : Torus m) (i : Fin m) : ℕ := (b i+1).val

theorem character_zero (ψ : AddChar (ZMod 3) K) {m : ℕ} (x : Torus m) :
    character ψ 0 x=1 := by simp [character]

theorem character_swap (ψ : AddChar (ZMod 3) K) {m : ℕ} (b x : Torus m) :
    character ψ b x=character ψ x b := by simp [character,mul_comm]

theorem character_sub (ψ : AddChar (ZMod 3) K) {m : ℕ} (b x y : Torus m) :
    character ψ b x*character ψ (-b) y=character ψ b (x-y) := by
  simp only [character,← prod_mul_distrib,Pi.neg_apply,Pi.sub_apply]
  apply prod_congr rfl
  intro i _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem character_sum (ψ : AddChar (ZMod 3) K) (hψ : ψ ≠ 1)
    {m : ℕ} (x : Torus m) :
    (∑ b : Torus m, character ψ b x)=if x=0 then 1 else 0 := by
  unfold character
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : ZMod 3) => ψ (x i*b))]
  have hs (i : Fin m) : (∑ b : ZMod 3, ψ (x i*b))=if x i=0 then 1 else 0 := by
    simpa [mul_comm, ZMod.card] using
      AddChar.sum_mulShift (x i) (AddChar.IsPrimitive.of_ne_one hψ)
  simp_rw [hs]
  by_cases hx : x=0
  · simp [hx]
  · rw [if_neg hx]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      apply hx
      funext i
      simpa using not_exists.mp h i
    apply prod_eq_zero (mem_univ i)
    simp [hi]

theorem full_of_all_moments (ψ : AddChar (ZMod 3) K) (hψ : ψ ≠ 1)
    {m : ℕ} (S : Finset (Torus m))
    (h : ∀ b, moment ψ S b=if b=0 then 1 else 0) : S=univ := by
  apply eq_univ_of_forall
  intro y
  have ht : (∑ b : Torus m, moment ψ S b*character ψ (-b) y)=1 := by
    simp_rw [h]
    simp [character_zero]
  have he : (∑ b : Torus m, moment ψ S b*character ψ (-b) y)=
      if y∈S then 1 else 0 := by
    unfold moment
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [character_sub,character_sum ψ hψ,sub_eq_zero]
    simp
  rw [he] at ht
  by_contra hy
  simp [hy] at ht

theorem exponent_complement {m : ℕ} (b : Torus m) :
    (∑ i, exponent b i)+(∑ i, exponent (-b) i)=2*m := by
  rw [← sum_add_distrib]
  have he (i : Fin m) : exponent b i+exponent (-b) i=2 := by
    simp only [exponent,Pi.neg_apply]
    generalize b i = r
    fin_cases r <;> decide
  simp_rw [he]
  simp [mul_comm]

theorem exponent_cast {m : ℕ} (b : Torus m) (i : Fin m) :
    (exponent b i : ZMod 3)-1=b i := by simp [exponent]

theorem exponent_one_iff {m : ℕ} (b : Torus m) :
    (∀ i, exponent b i=1) ↔ b=0 := by
  constructor
  · intro h
    funext i
    have hc := exponent_cast b i
    rw [h i] at hc
    simpa using hc.symm
  · intro h
    subst b
    intro i
    change (1 : ZMod 3).val=1
    decide

theorem canonical_monomial (ψ : AddChar (ZMod 3) K)
    {m : ℕ} (b x : Torus m) :
    (∏ i, ψ (x i)^(exponent b i))/(∏ i, ψ (x i))=character ψ b x := by
  rw [← prod_div_distrib]
  unfold character
  apply prod_congr rfl
  intro i _
  rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_sub_eq_div]
  congr 1
  rw [nsmul_eq_mul,← sub_one_mul,exponent_cast,mul_comm]

theorem moment_neg (ψ : AddChar (ZMod 3) K)
    {m : ℕ} (S : Finset (Torus m)) (hinv : ∀ x, x∈S ↔ -x∈S) (b : Torus m) :
    moment ψ S (-b)=moment ψ S b := by
  unfold moment
  apply sum_bij (fun x _ => -x)
  · intro x hx
    exact (hinv x).mp hx
  · intro x hx y hy hxy
    exact neg_injective hxy
  · intro y hy
    exact ⟨-y,(hinv y).mp hy,by simp⟩
  · intro x hx
    simp [character]

theorem full_of_canonical_moments (ψ : AddChar (ZMod 3) K) (hψ : ψ ≠ 1)
    {m : ℕ} (S : Finset (Torus m)) (hinv : ∀ x, x∈S ↔ -x∈S)
    (hm : ∀ a : Fin m → ℕ, (∑ i, a i) ≤ m+1 →
      (∑ x ∈ S, (∏ i, ψ (x i)^(a i))/(∏ i, ψ (x i)))=
        if ∀ i, a i=1 then 1 else 0) : S=univ := by
  apply full_of_all_moments ψ hψ S
  intro b
  have hc := exponent_complement b
  have one (c : Torus m) (hl : (∑ i, exponent c i) ≤ m+1) :
      moment ψ S c=if c=0 then 1 else 0 := by
    have h := hm (exponent c) hl
    simpa only [canonical_monomial,exponent_one_iff,moment] using h
  by_cases hb : (∑ i, exponent b i) ≤ m+1
  · exact one b hb
  · have hneg := one (-b) (by omega)
    simpa only [moment_neg ψ S hinv,neg_eq_zero] using hneg

theorem card_of_canonical_moments (ψ : AddChar (ZMod 3) K) (hψ : ψ ≠ 1)
    {m : ℕ} (S : Finset (Torus m)) (hinv : ∀ x, x∈S ↔ -x∈S)
    (hm : ∀ a : Fin m → ℕ, (∑ i, a i) ≤ m+1 →
      (∑ x ∈ S, (∏ i, ψ (x i)^(a i))/(∏ i, ψ (x i)))=
        if ∀ i, a i=1 then 1 else 0) : S.card=3^m := by
  rw [full_of_canonical_moments ψ hψ S hinv hm]
  simp [Torus]

theorem canonical_top_mass_odd {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {m : ℕ} (p : ι → Fin m → K) (hp : ∀ x∈S, ∀ i, p x i ≠ 0)
    (htop : (∑ x ∈ S, (∏ i, p x i)/(∏ i, p x i))=1) : Odd S.card := by
  have he : (S.card : K)=1 := by
    have hprod (x : ι) (hx : x∈S) : (∏ i, p x i) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun i _ => hp x hx i)
    have hs : (∑ x ∈ S, (∏ i, p x i)/(∏ i, p x i))=(S.card : K) := by
      calc
        _ = ∑ x ∈ S, (1 : K) := sum_congr rfl (fun x hx => div_self (hprod x hx))
        _ = _ := by simp
    rwa [hs] at htop
  rcases Nat.even_or_odd S.card with hc | hc
  · simp [CharTwo.natCast_eq_ite,hc] at he
  · exact hc

end CanonicalTraceGF4

theorem solution {K : Type*} [Field K] [CharP K 2]
    (ψ : AddChar (ZMod 3) K) (hψ : ψ ≠ 1)
    (m : ℕ) (S : Finset (Fin m → ZMod 3)) (hinv : ∀ x, x∈S ↔ -x∈S)
    (hm : ∀ a : Fin m → ℕ, (∑ i, a i) ≤ m+1 →
      (∑ x ∈ S, (∏ i, ψ (x i)^(a i))/(∏ i, ψ (x i)))=
        if ∀ i, a i=1 then 1 else 0) : S=Finset.univ ∧ S.card=3^m := by
  exact ⟨CanonicalTraceGF4.full_of_canonical_moments ψ hψ S hinv hm,
    CanonicalTraceGF4.card_of_canonical_moments ψ hψ S hinv hm⟩

#print axioms solution
