-- Prove2me | Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
-- name    : RNotes_PartI_Chapter02_Euler251Lattice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:40:49.58518+00:00
-- url     : https://prove2.me/theorems/ad7063f9-4345-5ffb-b59f-a9bf386632e6
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Euler251Lattice
-- statement:
--   Support module `RNotes.PartI.Chapter02.Euler251Lattice` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Euler251Lattice of the rnote repository at 70aab5fc.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.Euler251Lattice
open RNotes
open scoped BigOperators

abbrev Pair := ℤ × ℤ

def rot (e : ℤ) (r : Fin 5) (p : Pair) : Pair :=
  if r = 2 then (p.2,-p.1-e)
  else if r = 3 then (-p.2-e,p.1)
  else if r = 4 then (-p.1-e,-p.2-e)
  else p

def unrot (e : ℤ) (r : Fin 5) (p : Pair) : Pair :=
  if r = 2 then (-p.2-e,p.1)
  else if r = 3 then (p.2,-p.1-e)
  else if r = 4 then (-p.1-e,-p.2-e)
  else p

def core (e : ℤ) (r : Fin 5) (p : Pair) : Pair :=
  let s := p.1 - if r = 0 then 0 else e
  let t := p.2
  (2*s-t+(if r=0 then 0 else 1),s+2*t+e)

def latTo (e : ℤ) (p : Fin 5 × Pair) : Pair :=
  rot e p.1 (core e p.1 p.2)

def res (e : ℤ) (p : Pair) : Fin 5 :=
  ⟨((p.1-2*p.2+2*e)%5).toNat, by
    have h0 := Int.emod_nonneg (p.1-2*p.2+2*e)
      (by norm_num : (5:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (p.1-2*p.2+2*e)
      (by norm_num : (0:ℤ) < 5)
    have h2 := Int.toNat_of_nonneg h0
    omega⟩

def back (e : ℤ) (r : Fin 5) (p : Pair) : Pair :=
  let u := unrot e r p
  let x := u.1 - if r=0 then 0 else 1
  let y := u.2-e
  ((2*x+y)/5+(if r=0 then 0 else e),(-x+2*y)/5)

lemma res_to (e : ℤ) (r : Fin 5) (p : Pair) :
    res e (latTo e (r,p)) = r := by
  rcases p with ⟨s,t⟩
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    have hv : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by
      have hlt := r.isLt
      omega
    rcases hv with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases hc with h | h | h | h | h <;> subst r
  · apply Fin.ext <;>
      simp only [res, latTo, rot, core, Prod.fst, Prod.snd,
        if_pos (show (0 : Fin 5) = 0 by decide),
        if_neg (show (0 : Fin 5) ≠ 2 by decide),
        if_neg (show (0 : Fin 5) ≠ 3 by decide),
        if_neg (show (0 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Fin.ext <;>
      simp only [res, latTo, rot, core, Prod.fst, Prod.snd,
        if_neg (show (1 : Fin 5) ≠ 0 by decide),
        if_neg (show (1 : Fin 5) ≠ 2 by decide),
        if_neg (show (1 : Fin 5) ≠ 3 by decide),
        if_neg (show (1 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Fin.ext <;>
      simp only [res, latTo, rot, core, Prod.fst, Prod.snd,
        if_neg (show (2 : Fin 5) ≠ 0 by decide),
        if_pos (show (2 : Fin 5) = 2 by decide),
        if_neg (show (2 : Fin 5) ≠ 3 by decide),
        if_neg (show (2 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Fin.ext <;>
      simp only [res, latTo, rot, core, Prod.fst, Prod.snd,
        if_neg (show (3 : Fin 5) ≠ 0 by decide),
        if_neg (show (3 : Fin 5) ≠ 2 by decide),
        if_pos (show (3 : Fin 5) = 3 by decide),
        if_neg (show (3 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Fin.ext <;>
      simp only [res, latTo, rot, core, Prod.fst, Prod.snd,
        if_neg (show (4 : Fin 5) ≠ 0 by decide),
        if_neg (show (4 : Fin 5) ≠ 2 by decide),
        if_neg (show (4 : Fin 5) ≠ 3 by decide),
        if_pos (show (4 : Fin 5) = 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega

lemma back_to (e : ℤ) (r : Fin 5) (p : Pair) :
    back e r (latTo e (r,p)) = p := by
  rcases p with ⟨s,t⟩
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    have hv : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by
      have hlt := r.isLt
      omega
    rcases hv with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases hc with h | h | h | h | h <;> subst r
  · apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_pos (show (0 : Fin 5) = 0 by decide),
        if_neg (show (0 : Fin 5) ≠ 2 by decide),
        if_neg (show (0 : Fin 5) ≠ 3 by decide),
        if_neg (show (0 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (1 : Fin 5) ≠ 0 by decide),
        if_neg (show (1 : Fin 5) ≠ 2 by decide),
        if_neg (show (1 : Fin 5) ≠ 3 by decide),
        if_neg (show (1 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (2 : Fin 5) ≠ 0 by decide),
        if_pos (show (2 : Fin 5) = 2 by decide),
        if_neg (show (2 : Fin 5) ≠ 3 by decide),
        if_neg (show (2 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (3 : Fin 5) ≠ 0 by decide),
        if_neg (show (3 : Fin 5) ≠ 2 by decide),
        if_pos (show (3 : Fin 5) = 3 by decide),
        if_neg (show (3 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (4 : Fin 5) ≠ 0 by decide),
        if_neg (show (4 : Fin 5) ≠ 2 by decide),
        if_neg (show (4 : Fin 5) ≠ 3 by decide),
        if_pos (show (4 : Fin 5) = 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega

lemma to_back (e : ℤ) (r : Fin 5) (p : Pair)
    (hr : res e p = r) :
    latTo e (r,back e r p) = p := by
  rcases p with ⟨x,y⟩
  have h0 : 0 ≤ (x-2*y+2*e)%5 := Int.emod_nonneg _ (by norm_num)
  have hh := congrArg Fin.val hr
  change ((x-2*y+2*e)%5).toNat = r.val at hh
  have hm : (x-2*y+2*e)%5 = (r.val:ℤ) := by
    rw [← hh,Int.toNat_of_nonneg h0]
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    have hv : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by
      have hlt := r.isLt
      omega
    rcases hv with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases hc with h | h | h | h | h <;> rw [h] at hm ⊢
  · change (x-2*y+2*e)%5 = (0:ℤ) at hm
    apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_pos (show (0 : Fin 5) = 0 by decide),
        if_neg (show (0 : Fin 5) ≠ 2 by decide),
        if_neg (show (0 : Fin 5) ≠ 3 by decide),
        if_neg (show (0 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · change (x-2*y+2*e)%5 = (1:ℤ) at hm
    apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (1 : Fin 5) ≠ 0 by decide),
        if_neg (show (1 : Fin 5) ≠ 2 by decide),
        if_neg (show (1 : Fin 5) ≠ 3 by decide),
        if_neg (show (1 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · change (x-2*y+2*e)%5 = (2:ℤ) at hm
    apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (2 : Fin 5) ≠ 0 by decide),
        if_pos (show (2 : Fin 5) = 2 by decide),
        if_neg (show (2 : Fin 5) ≠ 3 by decide),
        if_neg (show (2 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · change (x-2*y+2*e)%5 = (3:ℤ) at hm
    apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (3 : Fin 5) ≠ 0 by decide),
        if_neg (show (3 : Fin 5) ≠ 2 by decide),
        if_pos (show (3 : Fin 5) = 3 by decide),
        if_neg (show (3 : Fin 5) ≠ 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega
  · change (x-2*y+2*e)%5 = (4:ℤ) at hm
    apply Prod.ext <;>
      simp only [back, latTo, rot, unrot, core, Prod.fst, Prod.snd,
        if_neg (show (4 : Fin 5) ≠ 0 by decide),
        if_neg (show (4 : Fin 5) ≠ 2 by decide),
        if_neg (show (4 : Fin 5) ≠ 3 by decide),
        if_pos (show (4 : Fin 5) = 4 by decide), if_true, if_false, sub_zero, add_zero] <;>
      norm_num <;> omega

def lat (e : ℤ) : (Fin 5 × Pair) ≃ Pair where
  toFun := latTo e
  invFun p := (res e p,back e (res e p) p)
  left_inv := by
    rintro ⟨r,p⟩
    change (res e (latTo e (r,p)),
      back e (res e (latTo e (r,p))) (latTo e (r,p)))=(r,p)
    rw [res_to,back_to]
  right_inv p := to_back e (res e p) p rfl

/-- Actual summation of the five congruence classes. -/
theorem sum_branches (e : ℤ) (w : Pair → ℂ)
    (hw : Summable w)
    (hrot : ∀ r p, w (rot e r p)=w p) :
    (∑' p : Pair,w p) =
      (∑' p : Pair,w (core e 0 p))+
        4*(∑' p : Pair,w (core e 1 p)) := by
  classical
  let u : Fin 5 × Pair → ℂ := fun p => w (lat e p)
  have hu : Summable u := (lat e).summable_iff.mpr hw
  have hb (r : Fin 5) :
      (∑' p : Pair,u (r,p)) =
        if r=0 then (∑' p : Pair,w (core e 0 p))
        else (∑' p : Pair,w (core e 1 p)) := by
    by_cases hr : r=0
    · subst r
      simp only [if_pos rfl]
      apply tsum_congr
      intro p
      exact hrot 0 (core e 0 p)
    · rw [if_neg hr]
      apply tsum_congr
      intro p
      change w (rot e r (core e r p))=w (core e 1 p)
      rw [hrot]
      simp [core,hr]
  calc
    _ = ∑' p : Fin 5 × Pair,u p := ((lat e).tsum_eq w).symm
    _ = ∑ r : Fin 5, ∑' p : Pair,u (r,p) := by
      rw [hu.tsum_prod,tsum_fintype]
    _ = _ := by
      simp_rw [hb]
      simp [Fin.sum_univ_succ] <;> ring

noncomputable def lane (z σ : ℂ) (N L : ℤ) (n : ℤ) : ℂ :=
  σ^n*z^(N*n^2+L*n)

noncomputable def S (z σ : ℂ) (N L : ℤ) : ℂ :=
  ∑' n : ℤ,lane z σ N L n

lemma sign_even (a k : ℤ) :
    (-1:ℂ)^(a+2*k)=(-1:ℂ)^a := by
  rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_mul]
  norm_num

/-- Generic actual theta term, with the signs and both triangular casts. -/
lemma theta_lane (z σ : ℂ) (hz : z ≠ 0)
    (hσ : σ=1 ∨ σ=-1) (N L : ℤ) (i j : ℕ)
    (hij : (i:ℤ)+(j:ℤ)=2*N) (hd : (i:ℤ)-(j:ℤ)=2*L)
    (n : ℤ) :
    ramanujanThetaTerm (σ*z^i) (σ*z^j) n=lane z σ N L n := by
  have hs0 : σ ≠ 0 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hs2 : σ^(2:ℤ)=1 := by
    rcases hσ with h|h <;> rw [h] <;> norm_num
  let a := thetaForwardInteger n
  let b := thetaBackwardInteger n
  have hsign : σ^a*σ^b=σ^n := by
    have hh : a-b=n := thetaForwardInteger_sub_backwardInteger n
    rw [← zpow_add₀ hs0,show a+b=n+2*b by linarith,
      zpow_add₀ hs0,zpow_mul,hs2,one_zpow,mul_one]
  have hx : (i:ℤ)*a+(j:ℤ)*b=N*n^2+L*n := by
    have h2 : 2*((i:ℤ)*a+(j:ℤ)*b)=
        ((i:ℤ)+(j:ℤ))*n^2+((i:ℤ)-(j:ℤ))*n := by
      dsimp [a,b]
      linear_combination
        (i:ℤ)*two_mul_thetaForwardInteger n+
        (j:ℤ)*two_mul_thetaBackwardInteger n
    rw [hij,hd] at h2
    linarith
  have ha : (σ*z^i)^thetaForwardExponent n=σ^a*z^((i:ℤ)*a) := by
    calc
      _ = (σ*z^(i:ℤ))^a := by
        dsimp [a]
        rw [← zpow_natCast (σ*z^i),thetaForwardExponent_cast,zpow_natCast]
      _ = _ := by rw [mul_zpow,← zpow_mul]
  have hb : (σ*z^j)^thetaBackwardExponent n=σ^b*z^((j:ℤ)*b) := by
    calc
      _ = (σ*z^(j:ℤ))^b := by
        dsimp [b]
        rw [← zpow_natCast (σ*z^j),thetaBackwardExponent_cast,zpow_natCast]
      _ = _ := by rw [mul_zpow,← zpow_mul]
  unfold ramanujanThetaTerm lane
  rw [ha,hb,← hx]
  rw [zpow_add₀ hz,← hsign]
  ring

lemma S_eq_theta (z σ : ℂ) (hz : z ≠ 0) (hσ : σ=1 ∨ σ=-1)
    (N L : ℤ) (i j : ℕ)
    (hij : (i:ℤ)+(j:ℤ)=2*N) (hd : (i:ℤ)-(j:ℤ)=2*L) :
    S z σ N L = ramanujanTheta (σ*z^i) (σ*z^j) := by
  unfold S ramanujanTheta
  exact tsum_congr (fun n => (theta_lane z σ hz hσ N L i j hij hd n).symm)

lemma lane_summable (z σ : ℂ) (hz : z ≠ 0) (hzn : ‖z‖ < 1)
    (hσ : σ=1 ∨ σ=-1) (N L : ℤ) (i j : ℕ)
    (hij : (i:ℤ)+(j:ℤ)=2*N) (hd : (i:ℤ)-(j:ℤ)=2*L)
    (hpos : i+j ≠ 0) : Summable (lane z σ N L) := by
  have hs2 : σ^2=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hp : (σ*z^i)*(σ*z^j)=z^(i+j) := by
    calc
      _ = σ^2*(z^i*z^j) := by ring
      _ = _ := by rw [hs2,one_mul,← pow_add]
  have hn : ‖(σ*z^i)*(σ*z^j)‖ < 1 := by
    rw [hp,norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hzn hpos
  have h := thetaSummable_of_norm_mul_lt_one _ _ hn
  unfold ThetaSummable at h
  exact h.congr (theta_lane z σ hz hσ N L i j hij hd)

private lemma prod_sum (f g : ℤ → ℂ) (hf : Summable f) (hg : Summable g) :
    (∑' p : Pair,f p.1*g p.2)=(∑' s,f s)*(∑' t,g t) :=
  (tsum_mul_tsum_of_summable_norm hf.norm hg.norm).symm

noncomputable def minusWeight (z : ℂ) (p : Pair) : ℂ :=
  (-1:ℂ)^(p.1+p.2)*z^(p.1^2+p.2^2)

noncomputable def halfWeight (z : ℂ) (p : Pair) : ℂ :=
  z^(p.1^2+p.1+p.2^2+p.2)

lemma minus_rot (z : ℂ) (r : Fin 5) (p : Pair) :
    minusWeight z (rot 0 r p)=minusWeight z p := by
  rcases p with ⟨x,y⟩
  by_cases h2 : r = 2
  · simp only [minusWeight, rot, if_pos h2, Prod.fst, Prod.snd, sub_zero]
    rw [show y + (-x) = x+y+2*(-x) by ring, sign_even,
      show y^2+(-x)^2 = x^2+y^2 by ring]
  by_cases h3 : r = 3
  · simp only [minusWeight, rot, if_neg h2, if_pos h3, Prod.fst, Prod.snd, sub_zero]
    rw [show -y+x = x+y+2*(-y) by ring, sign_even,
      show (-y)^2+x^2 = x^2+y^2 by ring]
  by_cases h4 : r = 4
  · simp only [minusWeight, rot, if_neg h2, if_neg h3, if_pos h4,
      Prod.fst, Prod.snd, sub_zero]
    rw [show -x+(-y) = x+y+2*(-x-y) by ring, sign_even,
      show (-x)^2+(-y)^2 = x^2+y^2 by ring]
  · simp only [rot, if_neg h2, if_neg h3, if_neg h4]

lemma half_rot (z : ℂ) (r : Fin 5) (p : Pair) :
    halfWeight z (rot 1 r p)=halfWeight z p := by
  rcases p with ⟨x,y⟩
  unfold halfWeight
  apply congrArg (fun n : ℤ => z ^ n)
  by_cases h2 : r = 2
  · simp only [rot, if_pos h2, Prod.fst, Prod.snd] <;> ring
  by_cases h3 : r = 3
  · simp only [rot, if_neg h2, if_pos h3, Prod.fst, Prod.snd] <;> ring
  by_cases h4 : r = 4
  · simp only [rot, if_neg h2, if_neg h3, if_pos h4, Prod.fst, Prod.snd] <;> ring
  · simp only [rot, if_neg h2, if_neg h3, if_neg h4]

lemma minus_as_pair (z : ℂ) (hz : z ≠ 0) (p : Pair) :
    minusWeight z p = lane z (-1) 1 0 p.1*lane z (-1) 1 0 p.2 := by
  unfold minusWeight lane
  rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_add₀ hz]
  simp only [one_mul,zero_mul,add_zero]
  ring

lemma half_as_pair (z : ℂ) (hz : z ≠ 0) (p : Pair) :
    halfWeight z p = lane z 1 1 1 p.1*lane z 1 1 1 p.2 := by
  unfold halfWeight lane
  simp only [one_zpow,one_mul]
  rw [show p.1^2+p.1+p.2^2+p.2=
    (p.1^2+p.1)+(p.2^2+p.2) by ring,zpow_add₀ hz]

lemma minus_core0 (z : ℂ) (hz : z ≠ 0) (p : Pair) :
    minusWeight z (core 0 0 p)=lane z (-1) 5 0 p.1*lane z (-1) 5 0 p.2 := by
  rcases p with ⟨s,t⟩
  have hc : core 0 0 (s,t) = (2*s-t,s+2*t) := by
    simp [core]
  rw [hc]
  simp only [minusWeight, lane, Prod.fst, Prod.snd, zero_mul, add_zero]
  rw [show (2*s-t)+(s+2*t)=s+t+2*s by ring,sign_even,
    show (2*s-t)^2+(s+2*t)^2=5*s^2+5*t^2 by ring,
    zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_add₀ hz]
  ring

lemma minus_core1 (z : ℂ) (hz : z ≠ 0) (p : Pair) :
    minusWeight z (core 0 1 p)=
      -z*(lane z (-1) 5 4 p.1*lane z (-1) 5 (-2) p.2) := by
  rcases p with ⟨s,t⟩
  have hc : core 0 1 (s,t) = (2*s-t+1,s+2*t) := by
    simp [core, show (1 : Fin 5) ≠ 0 by decide]
  rw [hc]
  simp only [minusWeight, lane, Prod.fst, Prod.snd]
  rw [show (2*s-t+1)+(s+2*t)=s+t+1+2*s by ring,sign_even,
    show (2*s-t+1)^2+(s+2*t)^2=
      1+(5*s^2+4*s)+(5*t^2+(-2)*t) by ring,
    zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
    zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
    zpow_add₀ hz,zpow_add₀ hz]
  simp only [zpow_one]
  ring

lemma half_core0 (z : ℂ) (hz : z ≠ 0) (p : Pair) :
    halfWeight z (core 1 0 p)=
      z^2*(lane z 1 5 5 p.1*lane z 1 5 5 p.2) := by
  rcases p with ⟨s,t⟩
  have hc : core 1 0 (s,t) = (2*s-t,s+2*t+1) := by
    simp [core]
  rw [hc]
  simp only [halfWeight, lane, Prod.fst, Prod.snd, one_zpow, one_mul]
  rw [show (2*s-t)^2+(2*s-t)+(s+2*t+1)^2+(s+2*t+1)=
    2+(5*s^2+5*s)+(5*t^2+5*t) by ring,
    zpow_add₀ hz,zpow_add₀ hz]
  simp only [show z ^ (2 : ℤ) = z ^ (2 : ℕ) from zpow_natCast z 2, mul_assoc]

lemma half_core1 (z : ℂ) (hz : z ≠ 0) (p : Pair) :
    halfWeight z (core 1 1 p)=lane z 1 5 (-1) p.1*lane z 1 5 3 p.2 := by
  rcases p with ⟨s,t⟩
  have hc : core 1 1 (s,t) = (2*(s-1)-t+1,(s-1)+2*t+1) := by
    simp [core, show (1 : Fin 5) ≠ 0 by decide]
  rw [hc]
  simp only [halfWeight, lane, Prod.fst, Prod.snd, one_zpow, one_mul]
  rw [show (2*(s-1)-t+1)^2+(2*(s-1)-t+1)+
      ((s-1)+2*t+1)^2+((s-1)+2*t+1)=
        (5*s^2+(-1)*s)+(5*t^2+3*t) by ring,zpow_add₀ hz]

theorem minus_lanes (z : ℂ) (hz : z ≠ 0) (hn : ‖z‖ < 1) :
    S z (-1) 1 0 ^2-S z (-1) 5 0 ^2 =
      -4*z*(S z (-1) 5 4*S z (-1) 5 (-2)) := by
  have h1 := lane_summable z (-1) hz hn (Or.inr rfl) 1 0 1 1
    (by norm_num) (by norm_num) (by decide)
  have h5 := lane_summable z (-1) hz hn (Or.inr rfl) 5 0 5 5
    (by norm_num) (by norm_num) (by decide)
  have h9 := lane_summable z (-1) hz hn (Or.inr rfl) 5 4 9 1
    (by norm_num) (by norm_num) (by decide)
  have h3 := lane_summable z (-1) hz hn (Or.inr rfl) 5 (-2) 3 7
    (by norm_num) (by norm_num) (by decide)
  have hw : Summable (minusWeight z) :=
    (summable_mul_of_summable_norm h1.norm h1.norm).congr
      (fun p => (minus_as_pair z hz p).symm)
  have h := sum_branches 0 (minusWeight z) hw (minus_rot z)
  have hleft : (∑' p : Pair, minusWeight z p) = S z (-1) 1 0 ^ 2 := by
    calc
      _ = ∑' p : Pair, (lane z (-1) 1 0 p.1 * lane z (-1) 1 0 p.2) :=
        tsum_congr (minus_as_pair z hz)
      _ = _ := by
        simpa only [S, pow_two] using
          prod_sum (lane z (-1) 1 0) (lane z (-1) 1 0) h1 h1
  have hzero : (∑' p : Pair, minusWeight z (core 0 0 p)) =
      S z (-1) 5 0 ^ 2 := by
    calc
      _ = ∑' p : Pair, (lane z (-1) 5 0 p.1 * lane z (-1) 5 0 p.2) :=
        tsum_congr (minus_core0 z hz)
      _ = _ := by
        simpa only [S, pow_two] using
          prod_sum (lane z (-1) 5 0) (lane z (-1) 5 0) h5 h5
  have hone : (∑' p : Pair, minusWeight z (core 0 1 p)) =
      (-z) * (S z (-1) 5 4 * S z (-1) 5 (-2)) := by
    calc
      _ = ∑' p : Pair, ((-z) *
          (lane z (-1) 5 4 p.1 * lane z (-1) 5 (-2) p.2)) :=
        tsum_congr (minus_core1 z hz)
      _ = (-z) * (∑' p : Pair,
          (lane z (-1) 5 4 p.1 * lane z (-1) 5 (-2) p.2)) :=
        tsum_mul_left
      _ = _ := by
        simpa only [S] using congrArg (fun v : ℂ => (-z) * v)
          (prod_sum (lane z (-1) 5 4) (lane z (-1) 5 (-2)) h9 h3)
  rw [hleft, hzero, hone] at h
  linear_combination h

theorem half_lanes (z : ℂ) (hz : z ≠ 0) (hn : ‖z‖ < 1) :
    S z 1 1 1 ^2-z^2*S z 1 5 5 ^2 =
      4*(S z 1 5 (-1)*S z 1 5 3) := by
  have h1 := lane_summable z 1 hz hn (Or.inl rfl) 1 1 2 0
    (by norm_num) (by norm_num) (by decide)
  have h5 := lane_summable z 1 hz hn (Or.inl rfl) 5 5 10 0
    (by norm_num) (by norm_num) (by decide)
  have h4 := lane_summable z 1 hz hn (Or.inl rfl) 5 (-1) 4 6
    (by norm_num) (by norm_num) (by decide)
  have h8 := lane_summable z 1 hz hn (Or.inl rfl) 5 3 8 2
    (by norm_num) (by norm_num) (by decide)
  have hw : Summable (halfWeight z) :=
    (summable_mul_of_summable_norm h1.norm h1.norm).congr
      (fun p => (half_as_pair z hz p).symm)
  have h := sum_branches 1 (halfWeight z) hw (half_rot z)
  have hleft : (∑' p : Pair, halfWeight z p) = S z 1 1 1 ^ 2 := by
    calc
      _ = ∑' p : Pair, (lane z 1 1 1 p.1 * lane z 1 1 1 p.2) :=
        tsum_congr (half_as_pair z hz)
      _ = _ := by
        simpa only [S, pow_two] using
          prod_sum (lane z 1 1 1) (lane z 1 1 1) h1 h1
  have hzero : (∑' p : Pair, halfWeight z (core 1 0 p)) =
      z ^ 2 * S z 1 5 5 ^ 2 := by
    calc
      _ = ∑' p : Pair, (z ^ 2 * (lane z 1 5 5 p.1 * lane z 1 5 5 p.2)) :=
        tsum_congr (half_core0 z hz)
      _ = z ^ 2 * (∑' p : Pair, (lane z 1 5 5 p.1 * lane z 1 5 5 p.2)) :=
        tsum_mul_left
      _ = _ := by
        have hp : (∑' p : Pair, (lane z 1 5 5 p.1 * lane z 1 5 5 p.2)) =
            S z 1 5 5 ^ 2 := by
          simpa only [S, pow_two] using
            prod_sum (lane z 1 5 5) (lane z 1 5 5) h5 h5
        exact congrArg (fun v : ℂ => z ^ (2 : ℕ) * v) hp
  have hone : (∑' p : Pair, halfWeight z (core 1 1 p)) =
      S z 1 5 (-1) * S z 1 5 3 := by
    calc
      _ = ∑' p : Pair, (lane z 1 5 (-1) p.1 * lane z 1 5 3 p.2) :=
        tsum_congr (half_core1 z hz)
      _ = _ := by
        simpa only [S] using prod_sum (lane z 1 5 (-1)) (lane z 1 5 3) h4 h8
  rw [hleft, hzero, hone] at h
  linear_combination h

end RNotes.PartI.Chapter02.Euler251Lattice


