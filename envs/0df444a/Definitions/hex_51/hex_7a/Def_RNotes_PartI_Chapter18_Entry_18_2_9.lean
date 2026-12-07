-- Prove2me | Definitions.hex_51.hex_7a.Def_RNotes_PartI_Chapter18_Entry_18_2_9
-- name    : RNotes_PartI_Chapter18_Entry_18_2_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:28:03.508742+00:00
-- url     : https://prove2.me/theorems/517a70c0-baf7-5066-912d-6a584ee3fb0a
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_9
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 43 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_9 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_4f.hex_0c.Def_RNotes_PartI_Chapter18_Entry_18_2_25
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.9

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.9.
The statement is the proposition `RNotes.PartI.Chapter18.entry09` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_9

open RNotes RNotes.PartI.Chapter18
open scoped BigOperators

private lemma diskPow (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma natPowZpow (q : ℂ) (k : ℕ) (n : ℤ) :
    (q^k)^n = q^((k:ℤ)*n) := by
  rw [zpow_mul, zpow_natCast]

private lemma phiHasSum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun n : ℤ => q^(n^2)) (phi q) := by
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact diskPow q hq 2 (by decide)
  have hterm (n : ℤ) : ramanujanThetaTerm q q n = q^(n^2) := by
    rw [thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring) n,
      div_self hq0, one_zpow, one_mul]
  have hs : Summable (ramanujanThetaTerm q q) :=
    thetaSummable_of_norm_mul_lt_one q q hd
  have hf : (fun n : ℤ => q^(n^2)) = ramanujanThetaTerm q q :=
    funext (fun n => (hterm n).symm)
  unfold phi
  rw [hf]
  exact hs.hasSum

private lemma phiProduct (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q = qPochhammerInfinity (-q) (q^2)^2 *
      qPochhammerInfinity (q^2) (q^2) := by
  have he : phi q = ramanujanTheta q q := by
    unfold phi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring) n,
      div_self hq0, one_zpow, one_mul]
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact diskPow q hq 2 (by decide)
  rw [he, ramanujanTheta_eq_thetaProduct q q hq0 hq0 hd,
    ramanujanThetaProduct, show q*q=q^2 by ring]
  ring

private lemma phiCross (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q * phi (-q) = phi (-(q^2))^2 := by
  have hQ := diskPow q hq 2 (by decide)
  have hp : qPochhammerInfinity (-q) (q^2) *
      qPochhammerInfinity q (q^2) =
        qPochhammerInfinity (q^2) ((q^2)^2) := by
    rw [mul_comm]
    exact qPochhammerInfinity_mul_neg q (q^2) hQ
  have he : qPochhammerInfinity (q^2) (q^2) =
      qPochhammerInfinity (q^2) ((q^2)^2) *
        qPochhammerInfinity ((q^2)^2) ((q^2)^2) := by
    have hsplit (a : ℂ) (ha : ‖a‖ < 1) :
        qPochhammerInfinity a a =
          qPochhammerInfinity a (a^2) *
            qPochhammerInfinity (a^2) (a^2) := by
      simpa only [pow_two] using qPochhammerInfinity_even_odd a a ha
    exact hsplit (q^2) hQ
  rw [phiProduct q hq hq0,
    phiProduct (-q) (by simpa only [norm_neg] using hq) (neg_ne_zero.mpr hq0),
    phiProduct (-(q^2)) (by simpa only [norm_neg] using hQ)
      (neg_ne_zero.mpr (pow_ne_zero 2 hq0))]
  simp only [neg_neg, neg_sq]
  calc
    _ = (qPochhammerInfinity (-q) (q^2) *
          qPochhammerInfinity q (q^2))^2 *
          qPochhammerInfinity (q^2) (q^2)^2 := by ring
    _ = _ := by rw [hp, he]; ring

private def quad (p : ℤ × ℤ) : ℤ :=
  p.1^2+p.1*p.2+p.2^2

private noncomputable def latticeTerm (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  q^(quad p)

private lemma quadBound (p : ℤ × ℤ) :
    p.1^2+p.2^2 ≤ 2*quad p := by
  unfold quad
  nlinarith [sq_nonneg (p.1+p.2)]

private lemma quadNonneg (p : ℤ × ℤ) : 0 ≤ quad p := by
  have h := quadBound p
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma quadNe (p : ℤ × ℤ) (hp : p ≠ (0,0)) : quad p ≠ 0 := by
  intro hz
  have h := quadBound p
  have h1 : p.1^2=0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  have h2 : p.2^2=0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  have hm : p.1=0 := by
    by_contra hh
    exact (pow_ne_zero 2 hh) h1
  have hn : p.2=0 := by
    by_contra hh
    exact (pow_ne_zero 2 hh) h2
  apply hp
  exact Prod.ext hm hn

private lemma normZpow (z : ℂ) (k : ℤ) (hk : 0 ≤ k) :
    ‖z^k‖ = ‖z‖^k.toNat := by
  calc
    _ = ‖z^(k.toNat:ℤ)‖ := by rw [Int.toNat_of_nonneg hk]
    _ = _ := by rw [zpow_natCast,norm_pow]

/-- A square-root Gaussian majorant, using 2Q(m,n) ≥ m²+n². -/
private lemma latticeSummable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (latticeTerm q) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2)
  have hr0 : r ≠ 0 := by
    intro h
    apply hq0
    rw [← hr,h]
    norm_num
  have hrn : ‖r‖ < 1 := by
    have hh : ‖r‖^2 < 1 := by rw [← norm_pow,hr]; exact hq
    have ha := (sq_lt_one_iff_abs_lt_one ‖r‖).mp hh
    simpa only [abs_of_nonneg (norm_nonneg r)] using ha
  have hs := (phiHasSum r hrn hr0).summable.norm
  apply (hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
  intro p
  have h1 : 0 ≤ p.1^2 := sq_nonneg _
  have h2 : 0 ≤ p.2^2 := sq_nonneg _
  have h3 : 0 ≤ 2*quad p := by linarith [quadNonneg p]
  have hb := quadBound p
  have hc1 := Int.toNat_of_nonneg h1
  have hc2 := Int.toNat_of_nonneg h2
  have hc3 := Int.toNat_of_nonneg h3
  have hk : (p.1^2).toNat+(p.2^2).toNat ≤ (2*quad p).toNat := by omega
  change ‖q^(quad p)‖ ≤ ‖r^(p.1^2)‖*‖r^(p.2^2)‖
  rw [← hr,natPowZpow r 2 (quad p)]
  change ‖r^(2*quad p)‖ ≤ ‖r^(p.1^2)‖*‖r^(p.2^2)‖
  rw [normZpow r _ h3,normZpow r _ h1,normZpow r _ h2,← pow_add]
  exact pow_le_pow_of_le_one (norm_nonneg r) hrn.le hk

private def residue (m : ℤ) : Fin 2 :=
  ⟨Int.toNat (m%2), by
    have h0 : 0 ≤ m%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : m%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

private def splitFirstEquiv : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (2*p.2.1+(p.1.val:ℤ),p.2.2)
  invFun p := (residue p.1,p.1/2,p.2)
  left_inv p := by
    rcases p with ⟨i,u,v⟩
    have hi0 : 0 ≤ (i.val:ℤ) := by positivity
    have hi2 : (i.val:ℤ) < 2 := by exact_mod_cast i.isLt
    have hm : (2*u+(i.val:ℤ))%2 = (i.val:ℤ) := by omega
    have hd : (2*u+(i.val:ℤ))/2 = u := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((2*u+(i.val:ℤ))%2) = i.val
      rw [hm]
      simp
    · change ((2*u+(i.val:ℤ))/2,v) = (u,v)
      rw [hd]
  right_inv p := by
    rcases p with ⟨m,n⟩
    have h0 : 0 ≤ m%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change (2*(m/2)+(Int.toNat (m%2):ℤ),n) = (m,n)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega

private lemma splitFirst (f : ℤ × ℤ → ℂ) (hf : Summable f) :
    (∑' p : ℤ × ℤ, f p) =
      (∑' p : ℤ × ℤ, f (2*p.1,p.2)) +
      (∑' p : ℤ × ℤ, f (2*p.1+1,p.2)) := by
  let g : Fin 2 × ℤ × ℤ → ℂ := fun p => f (splitFirstEquiv p)
  have hg : Summable g := (splitFirstEquiv.summable_iff (f := f)).mpr hf
  calc
    _ = ∑' p : Fin 2 × ℤ × ℤ, g p := (splitFirstEquiv.tsum_eq f).symm
    _ = _ := by
      rw [hg.tsum_prod,tsum_fintype,Fin.sum_univ_two]
      simp [g,splitFirstEquiv]

private lemma splitSecond (f : ℤ × ℤ → ℂ) (hf : Summable f) :
    (∑' p : ℤ × ℤ, f p) =
      (∑' p : ℤ × ℤ, f (p.1,2*p.2)) +
      (∑' p : ℤ × ℤ, f (p.1,2*p.2+1)) := by
  let g : ℤ × ℤ → ℂ := fun p => f p.swap
  have hg : Summable g := hf.prod_symm
  have h0 : (∑' p : ℤ × ℤ, g (2*p.1,p.2)) =
      (∑' p : ℤ × ℤ, f (p.1,2*p.2)) :=
    (Equiv.prodComm ℤ ℤ).tsum_eq (fun p => f (p.1,2*p.2))
  have h1 : (∑' p : ℤ × ℤ, g (2*p.1+1,p.2)) =
      (∑' p : ℤ × ℤ, f (p.1,2*p.2+1)) :=
    (Equiv.prodComm ℤ ℤ).tsum_eq (fun p => f (p.1,2*p.2+1))
  calc
    _ = ∑' p : ℤ × ℤ, g p := (Equiv.prodComm ℤ ℤ).tsum_eq f |>.symm
    _ = _ := by rw [splitFirst g hg,h0,h1]

private noncomputable def lane (q : ℂ) (i j : ℤ) : ℂ :=
  ∑' p : ℤ × ℤ, latticeTerm q (2*p.1+i,2*p.2+j)

private lemma rowSummable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℤ) :
    Summable (fun p : ℤ × ℤ => latticeTerm q (p.1,2*p.2+j)) := by
  apply (latticeSummable q hq hq0).comp_injective
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  change a.1=b.1 at h1
  change 2*a.2+j=2*b.2+j at h2
  exact Prod.ext h1 (by omega)

private lemma laneSplit (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    cubicA q = (lane q 0 0+lane q 1 0)+(lane q 0 1+lane q 1 1) := by
  have hs := splitSecond (latticeTerm q) (latticeSummable q hq hq0)
  have h0 := splitFirst (fun p : ℤ × ℤ => latticeTerm q (p.1,2*p.2+0))
    (rowSummable q hq hq0 0)
  have h1 := splitFirst (fun p : ℤ × ℤ => latticeTerm q (p.1,2*p.2+1))
    (rowSummable q hq hq0 1)
  simp only [add_zero] at h0 h1
  change cubicA q = _ at hs
  unfold lane
  simp only [add_zero]
  rw [hs,h0,h1]

private lemma laneSwap (q : ℂ) : lane q 0 1 = lane q 1 0 := by
  unfold lane
  calc
    _ = ∑' p : ℤ × ℤ, latticeTerm q (2*p.2+0,2*p.1+1) :=
      ((Equiv.prodComm ℤ ℤ).tsum_eq
        (fun p : ℤ × ℤ => latticeTerm q (2*p.1+0,2*p.2+1))).symm
    _ = _ := by
      apply tsum_congr
      intro p
      unfold latticeTerm quad
      congr 1 <;> ring

/-- Reflection (m,n) ↦ (m,-m-n) sends the odd-even class
to the odd-odd class without changing the quadratic form. -/
private def reflectLane : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1,-p.1-p.2-1)
  invFun p := (p.1,-p.1-p.2-1)
  left_inv p := by apply Prod.ext <;> dsimp <;> ring
  right_inv p := by apply Prod.ext <;> dsimp <;> ring

private lemma laneReflect (q : ℂ) : lane q 1 1 = lane q 1 0 := by
  unfold lane
  calc
    _ = ∑' p : ℤ × ℤ, latticeTerm q (2*p.1+1,2*(-p.1-p.2-1)+1) :=
      (reflectLane.tsum_eq (fun p : ℤ × ℤ =>
        latticeTerm q (2*p.1+1,2*p.2+1))).symm
    _ = _ := by
      apply tsum_congr
      intro p
      unfold latticeTerm quad
      congr 1 <;> ring

private noncomputable def A (q : ℂ) : ℂ := phi q * phi (q^3)

private def shear : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1-p.2,p.2)
  invFun p := (p.1+p.2,p.2)
  left_inv p := by apply Prod.ext <;> dsimp <;> ring
  right_inv p := by apply Prod.ext <;> dsimp <;> ring

set_option maxHeartbeats 2000000 in
/-- Completing the square in the even-second-coordinate sublattice. -/
private lemma A_lanes (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    A q = lane q 0 0 + lane q 1 0 := by
  let g : ℤ × ℤ → ℂ := fun p => latticeTerm q (p.1,2*p.2)
  have hg : Summable g := by
    simpa only [g,add_zero] using rowSummable q hq hq0 0
  have h3 := diskPow q hq 3 (by decide)
  have h3zero : q^3 ≠ 0 := pow_ne_zero 3 hq0
  have hf := phiHasSum q hq hq0
  have hh := phiHasSum (q^3) h3 h3zero
  have hprod : Summable (fun p : ℤ × ℤ => q^(p.1^2)*(q^3)^(p.2^2)) :=
    summable_mul_of_summable_norm
      (f := fun n : ℤ => q^(n^2)) (g := fun n : ℤ => (q^3)^(n^2))
      hf.summable.norm hh.summable.norm
  have hpair : HasSum (fun p : ℤ × ℤ => q^(p.1^2)*(q^3)^(p.2^2)) (A q) := by
    unfold A
    exact HasSum.mul
      (f := fun n : ℤ => q^(n^2)) (g := fun n : ℤ => (q^3)^(n^2))
      hf hh hprod
  have he (p : ℤ × ℤ) : q^(p.1^2)*(q^3)^(p.2^2) = g (shear p) := by
    have hp : (q^3)^(p.2^2) = q^((3:ℤ)*p.2^2) :=
      natPowZpow q 3 (p.2^2)
    change q^(p.1^2)*(q^3)^(p.2^2) =
      q^((p.1-p.2)^2+(p.1-p.2)*(2*p.2)+(2*p.2)^2)
    rw [hp,← zpow_add₀ hq0]
    exact congrArg (fun n : ℤ => q^n) (by ring)
  calc
    _ = ∑' p : ℤ × ℤ, (q^(p.1^2)*(q^3)^(p.2^2)) := hpair.tsum_eq.symm
    _ = ∑' p : ℤ × ℤ, g (shear p) := tsum_congr he
    _ = ∑' p : ℤ × ℤ, g p := shear.tsum_eq g
    _ = _ := by
      have hsplit := splitFirst g hg
      simpa only [g,lane,add_zero] using hsplit

private lemma negEvenZpow (q : ℂ) (k : ℤ) :
    (-q)^((2:ℤ)*k) = q^((2:ℤ)*k) := by
  calc
    _ = ((-q)^(2:ℕ))^k := (natPowZpow (-q) 2 k).symm
    _ = (q^(2:ℕ))^k := by rw [neg_sq]
    _ = _ := natPowZpow q 2 k

private lemma laneEvenNeg (q : ℂ) (hq0 : q ≠ 0) :
    lane (-q) 0 0 = lane q 0 0 := by
  unfold lane
  apply tsum_congr
  intro p
  let k : ℤ := 2*(p.1^2+p.1*p.2+p.2^2)
  have he : quad (2*p.1+0,2*p.2+0)=2*k := by
    dsimp only [quad,k]
    ring
  unfold latticeTerm
  rw [he]
  exact negEvenZpow q k

private lemma laneOddNeg (q : ℂ) (hq0 : q ≠ 0) :
    lane (-q) 1 0 = -lane q 1 0 := by
  unfold lane
  rw [← tsum_neg]
  apply tsum_congr
  intro p
  let k : ℤ := 2*p.1^2+2*p.1+2*p.1*p.2+p.2+2*p.2^2
  have he : quad (2*p.1+1,2*p.2+0)=2*k+1 := by
    dsimp only [quad,k]
    ring
  unfold latticeTerm
  rw [he,zpow_add₀ (neg_ne_zero.mpr hq0),zpow_add₀ hq0,
    zpow_one,zpow_one,negEvenZpow q k]
  ring

private lemma cubicRectangular (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    cubicA q = 2*A q-A (-q) := by
  have h := laneSplit q hq hq0
  rw [laneSwap q,laneReflect q] at h
  have ha := A_lanes q hq hq0
  have hb := A_lanes (-q) (by simpa only [norm_neg] using hq)
    (neg_ne_zero.mpr hq0)
  rw [laneEvenNeg q hq0,laneOddNeg q hq0] at hb
  linear_combination h-2*ha+hb

private lemma ACross (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    A q*A (-q) = A (-(q^2))^2 := by
  have h3 := diskPow q hq 3 (by decide)
  have h3zero : q^3 ≠ 0 := pow_ne_zero 3 hq0
  have h1 := phiCross q hq hq0
  have h2 := phiCross (q^3) h3 h3zero
  unfold A
  rw [show (-q)^3= -(q^3) by ring,show (-(q^2))^3= -((q^3)^2) by ring]
  calc
    _ = (phi q*phi (-q))*(phi (q^3)*phi (-(q^3))) := by ring
    _ = _ := by rw [h1,h2]; ring

private noncomputable def T (Q z : ℂ) (n : ℕ) : ℂ :=
  (principal3 (n+1) : ℂ)*((n+1 : ℕ) : ℂ)*z^(n+1)/(1-Q^(n+1))

private noncomputable def S (Q z : ℂ) : ℂ :=
  ∑' n : ℕ, T Q z n

private lemma denLower (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-‖Q‖ ≤ ‖1-Q^(n+1)‖ := by
  have hp : ‖Q‖^(n+1) ≤ ‖Q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have h := norm_sub_norm_le (1:ℂ) (Q^(n+1))
  rw [norm_one,norm_pow] at h
  linarith

private lemma denNe (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-Q^(n+1) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (denLower Q hQ n))

private lemma T_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (T Q z) := by
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (r := ‖z‖) (by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz)).summable
  have hg' : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*‖z‖^n) := by
    simpa only [Nat.choose_one_right] using hg
  have hm : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*‖z‖^(n+1)/(1-‖Q‖)) := by
    have hh := hg'.mul_right (‖z‖*(1-‖Q‖)⁻¹)
    simpa only [pow_succ,div_eq_mul_inv,mul_assoc] using hh
  apply hm.of_norm_bounded
  intro n
  have hb :
      ‖((n+1 : ℕ) : ℂ)*z^(n+1)/(1-Q^(n+1))‖ ≤
        ((n+1 : ℕ) : ℝ)*‖z‖^(n+1)/(1-‖Q‖) := by
    rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ)
      (denLower Q hQ n)
  by_cases hn : (n+1)%3=0
  · simp only [T,principal3,hn,if_true,Int.cast_zero,zero_mul,zero_div,norm_zero]
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg z) _))
      (sub_nonneg.mpr hQ.le)
  · simpa only [T,principal3,hn,if_false,Int.cast_one,one_mul] using hb

private lemma negEven (q : ℂ) (n : ℕ) :
    (-q)^(2*n)=q^(2*n) := by rw [pow_mul (-q) 2 n,neg_sq,← pow_mul]

private lemma negOdd (q : ℂ) (n : ℕ) :
    (-q)^(2*n+1)= -(q^(2*n+1)) := by
  rw [pow_succ (-q) (2*n),pow_succ q (2*n),negEven]
  ring

private lemma principalDouble (n : ℕ) : principal3 (2*n)=principal3 n := by
  have he : (2*n)%3=0 ↔ n%3=0 := by omega
  simp only [principal3,he]

/-- The sum of the unsigned and signed series retains just the even
positive indices, with a factor 2 from the two signs and 2 from the weight. -/
private lemma signedSeries (q : ℂ) (hq : ‖q‖ < 1) :
    S q q+S q (-q)=4*S (q^2) (q^2) := by
  let f : ℕ → ℂ := fun n => T q q n+T q (-q) n
  have h1 := T_summable q q hq hq
  have h2 := T_summable q (-q) hq (by simpa only [norm_neg] using hq)
  have hf : Summable f := h1.add h2
  have he : Summable (fun n : ℕ => f (2*n)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hzero (n : ℕ) : f (2*n)=0 := by
    dsimp only [f,T]
    rw [negOdd q n]
    ring
  have hfour (n : ℕ) : f (2*n+1)=4*T (q^2) (q^2) n := by
    dsimp only [f,T]
    rw [show 2*n+1+1=2*(n+1) by omega,principalDouble,negEven,pow_mul]
    push_cast
    ring
  have hsplit := tsum_even_add_odd (f := f) he ho
  rw [tsum_congr hzero,tsum_zero,zero_add] at hsplit
  calc
    _ = ∑' n : ℕ, f n := (h1.tsum_add h2).symm
    _ = ∑' n : ℕ, f (2*n+1) := hsplit.symm
    _ = ∑' n : ℕ, (4*T (q^2) (q^2) n) := tsum_congr hfour
    _ = _ := by rw [tsum_mul_left]; rfl

private lemma altTerm (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    T (-q) q n = T q q n-T (q^2) (q^2) n+T (q^2) (-(q^2)) n := by
  have hQ := diskPow q hq 2 (by decide)
  have hn : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have h1 := denNe q hq n
  have h2 := denNe (-q) hn n
  have h3 := denNe (q^2) hQ n
  have hs : (q^2)^(n+1)=(q^(n+1))^2 := by
    rw [← pow_mul q 2 (n+1),← pow_mul q (n+1) 2,Nat.mul_comm 2 (n+1)]
  have hm : (-(q^2))^(n+1)=q^(n+1)*(-q)^(n+1) := by
    rw [show -(q^2)=q*(-q) by ring,mul_pow]
  rw [hs] at h3
  unfold T
  rw [hs,hm]
  by_cases he : (n+1)%2=0
  · have hk : n+1=2*((n+1)/2) := by omega
    have hsign : (-q)^(n+1)=q^(n+1) := by
      calc
        _ = (-q)^(2*((n+1)/2)) := congrArg (fun k : ℕ => (-q)^k) hk
        _ = q^(2*((n+1)/2)) := negEven q _
        _ = _ := congrArg (fun k : ℕ => q^k) hk.symm
    rw [hsign]
    field_simp [h1,h3] <;> ring
  · have hk : n+1=2*((n+1)/2)+1 := by omega
    have hsign : (-q)^(n+1)= -(q^(n+1)) := by
      calc
        _ = (-q)^(2*((n+1)/2)+1) := congrArg (fun k : ℕ => (-q)^k) hk
        _ = -(q^(2*((n+1)/2)+1)) := negOdd q _
        _ = _ := congrArg (fun k : ℕ => -(q^k)) hk.symm
    rw [hsign] at h2 ⊢
    field_simp [h1,h2,h3] <;> ring

private lemma altSeries (q : ℂ) (hq : ‖q‖ < 1) :
    S (-q) q=S q q-S (q^2) (q^2)+S (q^2) (-(q^2)) := by
  have hQ := diskPow q hq 2 (by decide)
  have h1 := T_summable q q hq hq
  have h2 := T_summable (q^2) (q^2) hQ hQ
  have h3 := T_summable (q^2) (-(q^2)) hQ (by simpa only [norm_neg] using hQ)
  unfold S
  rw [← h1.tsum_sub h2,← (h1.sub h2).tsum_add h3]
  exact tsum_congr (altTerm q hq)

/-- The previously proved mixed-theta square identity. -/
private lemma squareA (q : ℂ) (hq : ‖q‖ < 1) :
    A q^2=1+4*S (-q) q := by
  have h := RNotes.PartI.Chapter18.Entry_18_2_25.entry_18_2_25 q hq
  change phi q^2*phi (q^3)^2=1+4*S (-q) q at h
  unfold A
  rw [mul_pow]
  exact h

/-- Entry 18.2.9: `entry09` holds for all parameters. -/
theorem entry_18_2_9 (q : ℂ) : RNotes.PartI.Chapter18.entry09 q := by
  intro hq
  change ‖q‖ < 1 at hq
  change cubicA q^2=1+12*S q q
  by_cases hq0 : q=0
  · subst q
    have ha : cubicA 0=1 := by
      change (∑' p : ℤ × ℤ, (0:ℂ)^(quad p))=1
      rw [tsum_eq_single ((0,0):ℤ × ℤ)]
      · simp [quad]
      · intro p hp
        simp [zero_zpow,quadNe p hp]
    simp [ha,S,T,pow_succ]
  · have hQ := diskPow q hq 2 (by decide)
    have hlat := cubicRectangular q hq hq0
    have hc := ACross q hq hq0
    have h1 := squareA q hq
    have h2 := squareA (-q) (by simpa only [norm_neg] using hq)
    have h3 := squareA (-(q^2)) (by simpa only [norm_neg] using hQ)
    rw [neg_neg] at h2 h3
    have hJ := altSeries q hq
    have hM := signedSeries q hq
    calc
      cubicA q^2 = 4*A q^2+A (-q)^2-4*(A q*A (-q)) := by
        rw [hlat]
        ring
      _ = 4*A q^2+A (-q)^2-4*A (-(q^2))^2 := by rw [hc]
      _ = 1+16*S (-q) q+4*S q (-q)-16*S (q^2) (-(q^2)) := by
        rw [h1,h2,h3]
        ring
      _ = _ := by
        rw [hJ]
        linear_combination 4*hM

end RNotes.PartI.Chapter18.Entry_18_2_9


