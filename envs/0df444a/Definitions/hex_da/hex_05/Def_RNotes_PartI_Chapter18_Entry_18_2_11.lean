-- Prove2me | Definitions.hex_da.hex_05.Def_RNotes_PartI_Chapter18_Entry_18_2_11
-- name    : RNotes_PartI_Chapter18_Entry_18_2_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:59:05.600762+00:00
-- url     : https://prove2.me/theorems/da05f2e5-632d-5e43-931f-620d5109f379
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_11
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 114 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_11 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_51.hex_7a.Def_RNotes_PartI_Chapter18_Entry_18_2_9
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_f8.hex_fd.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EisensteinHasSum
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.11

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.11.
The statement is the proposition `RNotes.PartI.Chapter18.entry11` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_11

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

open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Topology Pointwise

private lemma divisors12 : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide

private def row0 (d : ℕ) : ℤ :=
  if d = 1 then -4 else
  if d = 2 then 10 else
  if d = 3 then -4 else
  if d = 4 then -4 else
  if d = 6 then 10 else
  if d = 12 then -4 else 0

private lemma row0_criterion : EtaQuotientCriterion 12 row0 2 := by
  refine ⟨by decide, by decide, ?_, ⟨1, by norm_num⟩, ?_, ?_, ⟨12, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors12, row0, Finset.sum_insert]
  · decide
  · decide
  · norm_num [etaCharacterArgument, divisors12, row0, Finset.prod_insert]
  · intro c hc
    have hc' : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 12 := by
      simpa [divisors12] using hc
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [etaQuotientCuspOrder, etaQuotientCuspWidth, divisors12,
        row0, Finset.sum_insert]

private def row1 (d : ℕ) : ℤ :=
  if d = 1 then 4 else
  if d = 2 then -2 else
  if d = 3 then 4 else
  if d = 4 then 0 else
  if d = 6 then -2 else
  if d = 12 then 0 else 0

private lemma row1_criterion : EtaQuotientCriterion 12 row1 2 := by
  refine ⟨by decide, by decide, ?_, ⟨1, by norm_num⟩, ?_, ?_, ⟨3/4, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors12, row1, Finset.sum_insert]
  · decide
  · decide
  · norm_num [etaCharacterArgument, divisors12, row1, Finset.prod_insert]
  · intro c hc
    have hc' : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 12 := by
      simpa [divisors12] using hc
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [etaQuotientCuspOrder, etaQuotientCuspWidth, divisors12,
        row1, Finset.sum_insert]

private def row2 (d : ℕ) : ℤ :=
  if d = 1 then 0 else
  if d = 2 then 4 else
  if d = 3 then 0 else
  if d = 4 then -2 else
  if d = 6 then 4 else
  if d = 12 then -2 else 0

private lemma row2_criterion : EtaQuotientCriterion 12 row2 2 := by
  refine ⟨by decide, by decide, ?_, ⟨1, by norm_num⟩, ?_, ?_, ⟨3, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors12, row2, Finset.sum_insert]
  · decide
  · decide
  · norm_num [etaCharacterArgument, divisors12, row2, Finset.prod_insert]
  · intro c hc
    have hc' : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 12 := by
      simpa [divisors12] using hc
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [etaQuotientCuspOrder, etaQuotientCuspWidth, divisors12,
        row2, Finset.sum_insert]

private noncomputable def eProd (q : ℂ) : ℂ := qPochhammerInfinity q q

private lemma eProd_ne (q : ℂ) (hq : ‖q‖ < 1) : eProd q ≠ 0 := by
  unfold eProd
  apply qPochhammerInfinity_ne_zero q q hq
  intro n
  change 1 - q * q ^ n ≠ 0
  intro h
  have hp : q ^ (n+1) = 1 := by
    rw [pow_succ']
    exact (sub_eq_zero.mp h).symm
  have hn := diskPow q hq (n+1) (by omega)
  rw [hp, norm_one] at hn
  exact (lt_irrefl 1) hn

private lemma eSplit (q : ℂ) (hq : ‖q‖ < 1) :
    eProd q = qPochhammerInfinity q (q^2) * eProd (q^2) := by
  simpa only [eProd, pow_two] using qPochhammerInfinity_even_odd q q hq

private lemma phiEuler (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q = eProd (q^2)^5 / (eProd q^2 * eProd (q^4)^2) := by
  have h2 := diskPow q hq 2 (by decide)
  have h4 := diskPow q hq 4 (by decide)
  have hs := eSplit q hq
  have ht := eSplit (q^2) h2
  rw [show (q^2)^2 = q^4 by ring] at ht
  have hu := qPochhammerInfinity_mul_neg q (q^2) h2
  rw [show (q^2)^2 = q^4 by ring] at hu
  rw [phiProduct q hq hq0]
  change qPochhammerInfinity (-q) (q^2)^2 * eProd (q^2) = _
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 (eProd_ne q hq))
    (pow_ne_zero 2 (eProd_ne (q^4) h4)))).2
  rw [hs]
  calc
    _ = (qPochhammerInfinity q (q^2) * qPochhammerInfinity (-q) (q^2))^2 *
          eProd (q^2)^3 * eProd (q^4)^2 := by ring
    _ = (qPochhammerInfinity (q^2) (q^4) * eProd (q^4))^2 *
          eProd (q^2)^3 := by rw [hu]; ring
    _ = _ := by rw [← ht]; ring

private lemma phiNegEuler (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi (-q) = eProd q^2 / eProd (q^2) := by
  have h2 := diskPow q hq 2 (by decide)
  rw [phiProduct (-q) (by simpa only [norm_neg] using hq) (neg_ne_zero.mpr hq0),
    neg_neg, neg_sq]
  change qPochhammerInfinity q (q^2)^2 * eProd (q^2) = _
  apply (eq_div_iff (eProd_ne (q^2) h2)).2
  rw [eSplit q hq]
  ring

private noncomputable def Q (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

private noncomputable def P (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * z / 12)

private lemma Q_ne (z : ℂ) : Q z ≠ 0 := Complex.exp_ne_zero _

private lemma Q_disk (τ : ℍ) : ‖Q (τ : ℂ)‖ < 1 := by
  exact UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

private lemma Q_scale (d : ℕ) (z : ℂ) : Q ((d : ℂ)*z) = Q z ^ d := by
  unfold Q
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma etaScale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d : ℂ)*z) = P z ^ d * eProd (Q z ^ d) := by
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct]
  unfold RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct
  have hp : Complex.exp ((Real.pi : ℂ)*Complex.I*((d:ℂ)*z)/12) = P z ^ d := by
    unfold P
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hp]
  change P z ^ d * (∏' n : ℕ, (1 - Q ((d:ℂ)*z) ^ (n+1))) = _
  rw [Q_scale]
  congr 1
  unfold eProd qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor, pow_succ']

private lemma etaRow0 (τ : ℍ) :
    etaQuotient 12 row0 (τ : ℂ) = A (Q (τ : ℂ))^2 := by
  let q := Q (τ : ℂ)
  let p := P (τ : ℂ)
  have hq : ‖q‖ < 1 := Q_disk τ
  have hq0 : q ≠ 0 := Q_ne _
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  have he (d : ℕ) (hd : d ≠ 0) : eProd (q^d) ≠ 0 := eProd_ne _ (diskPow q hq d hd)
  have h1 : eProd q ≠ 0 := eProd_ne _ hq
  change etaQuotient 12 row0 (τ : ℂ) = A q^2
  unfold A
  rw [phiEuler q hq hq0, phiEuler (q^3) (diskPow q hq 3 (by decide)) (pow_ne_zero 3 hq0)]
  simp only [← pow_mul]
  have hη1 : ModularForm.eta (τ : ℂ) = p * eProd q := by
    simpa [p,q] using etaScale 1 (τ : ℂ)
  have hη2 : ModularForm.eta (2*(τ : ℂ)) = p^2 * eProd (q^2) := etaScale 2 _
  have hη3 : ModularForm.eta (3*(τ : ℂ)) = p^3 * eProd (q^3) := etaScale 3 _
  have hη4 : ModularForm.eta (4*(τ : ℂ)) = p^4 * eProd (q^4) := etaScale 4 _
  have hη6 : ModularForm.eta (6*(τ : ℂ)) = p^6 * eProd (q^6) := etaScale 6 _
  have hη12 : ModularForm.eta (12*(τ : ℂ)) = p^12 * eProd (q^12) := etaScale 12 _
  norm_num [etaQuotient, divisors12, row0, Finset.prod_insert, hη1, hη2, hη3, hη4,
    hη6, hη12, _root_.zpow_neg, _root_.zpow_natCast]
  field_simp [hp, h1, he 2 (by decide), he 3 (by decide), he 4 (by decide),
    he 6 (by decide), he 12 (by decide)] <;> ring

private lemma etaRow1 (τ : ℍ) :
    etaQuotient 12 row1 (τ : ℂ) = A (-(Q (τ : ℂ)))^2 := by
  let q := Q (τ : ℂ)
  let p := P (τ : ℂ)
  have hq : ‖q‖ < 1 := Q_disk τ
  have hq0 : q ≠ 0 := Q_ne _
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  have he (d : ℕ) (hd : d ≠ 0) : eProd (q^d) ≠ 0 := eProd_ne _ (diskPow q hq d hd)
  change etaQuotient 12 row1 (τ : ℂ) = A (-q)^2
  unfold A
  rw [show (-q)^3 = -(q^3) by ring, phiNegEuler q hq hq0,
    phiNegEuler (q^3) (diskPow q hq 3 (by decide)) (pow_ne_zero 3 hq0)]
  simp only [← pow_mul]
  have hη1 : ModularForm.eta (τ : ℂ) = p * eProd q := by
    simpa [p,q] using etaScale 1 (τ : ℂ)
  have hη2 : ModularForm.eta (2*(τ : ℂ)) = p^2 * eProd (q^2) := etaScale 2 _
  have hη3 : ModularForm.eta (3*(τ : ℂ)) = p^3 * eProd (q^3) := etaScale 3 _
  have hη6 : ModularForm.eta (6*(τ : ℂ)) = p^6 * eProd (q^6) := etaScale 6 _
  norm_num [etaQuotient, divisors12, row1, Finset.prod_insert, hη1,hη2,hη3,hη6,
    _root_.zpow_neg, _root_.zpow_natCast]
  field_simp [hp, he 2 (by decide), he 6 (by decide)] <;> ring

private lemma etaRow2 (τ : ℍ) :
    etaQuotient 12 row2 (τ : ℂ) = A (-(Q (τ : ℂ)^2))^2 := by
  let q := Q (τ : ℂ)
  let p := P (τ : ℂ)
  have hq : ‖q‖ < 1 := Q_disk τ
  have hq0 : q ≠ 0 := Q_ne _
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  have he (d : ℕ) (hd : d ≠ 0) : eProd (q^d) ≠ 0 := eProd_ne _ (diskPow q hq d hd)
  change etaQuotient 12 row2 (τ : ℂ) = A (-(q^2))^2
  unfold A
  rw [show (-(q^2))^3 = -(q^6) by ring,
    phiNegEuler (q^2) (diskPow q hq 2 (by decide)) (pow_ne_zero 2 hq0),
    phiNegEuler (q^6) (diskPow q hq 6 (by decide)) (pow_ne_zero 6 hq0)]
  simp only [← pow_mul]
  have hη2 : ModularForm.eta (2*(τ : ℂ)) = p^2 * eProd (q^2) := etaScale 2 _
  have hη4 : ModularForm.eta (4*(τ : ℂ)) = p^4 * eProd (q^4) := etaScale 4 _
  have hη6 : ModularForm.eta (6*(τ : ℂ)) = p^6 * eProd (q^6) := etaScale 6 _
  have hη12 : ModularForm.eta (12*(τ : ℂ)) = p^12 * eProd (q^12) := etaScale 12 _
  norm_num [etaQuotient, divisors12, row2, Finset.prod_insert, hη2,hη4,hη6,hη12,
    _root_.zpow_neg, _root_.zpow_natCast]
  field_simp [hp, he 4 (by decide), he 12 (by decide)] <;> ring

private lemma cubicSquareMF :
    ∃ F : ModularForm (Gamma0Real 12) 2, ∀ τ : ℍ, F τ = cubicA (Q (τ : ℂ))^2 := by
  obtain ⟨F0,h0⟩ := etaQuotientModularCriterion 12 row0 2 row0_criterion
  obtain ⟨F1,h1⟩ := etaQuotientModularCriterion 12 row1 2 row1_criterion
  obtain ⟨F2,h2⟩ := etaQuotientModularCriterion 12 row2 2 row2_criterion
  refine ⟨(4 : ℂ) • F0 + F1 - (4 : ℂ) • F2, ?_⟩
  intro τ
  change 4*F0 τ + F1 τ - 4*F2 τ = _
  rw [h0 τ,h1 τ,h2 τ,etaRow0,etaRow1,etaRow2]
  have hh := cubicRectangular (Q (τ : ℂ)) (Q_disk τ) (Q_ne _)
  have hc := ACross (Q (τ : ℂ)) (Q_disk τ) (Q_ne _)
  rw [hh]
  calc
    _ = 4*A (Q (τ : ℂ))^2 + A (-(Q (τ : ℂ)))^2 -
          4*(A (Q (τ : ℂ))*A (-(Q (τ : ℂ)))) := by rw [hc]
    _ = _ := by ring

/-! Level restriction and the oldform at 3τ. -/

private noncomputable def restrictMF {Γ Δ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} (h : Γ ≤ Δ) (F : ModularForm Δ k) : ModularForm Γ k where
  toSlashInvariantForm :=
    { toFun := F
      slash_action_eq' := fun g hg => F.slash_action_eq' g (h hg) }
  holo' := F.holo'
  bdd_at_cusps' := fun hc => F.bdd_at_cusps' (hc.mono h)

private lemma gamma12_le_SL : Gamma0Real 12 ≤ 𝒮ℒ := by
  intro g hg
  rcases hg with ⟨γ,hγ,rfl⟩
  exact ⟨γ,rfl⟩

private noncomputable def scale3 : GL (Fin 2) ℝ :=
  ⟨!![3,0;0,1], !![1/3,0;0,1],
    by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply],
    by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

private lemma scale3_det : scale3.det.val = 3 := by
  change Matrix.det (!![3,0;0,1] : Matrix (Fin 2) (Fin 2) ℝ) = 3
  norm_num [Matrix.det_fin_two]

private lemma scale3_coe_smul (τ : ℍ) : ((scale3 • τ : ℍ) : ℂ) = 3*(τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [scale3_det]; norm_num)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, scale3]

private lemma conjugate3 (g : GL (Fin 2) ℝ) (hg : g ∈ Gamma0Real 12) :
    scale3*g*scale3⁻¹ ∈ 𝒮ℒ := by
  rcases hg with ⟨γ,hγ,rfl⟩
  have h12 : (12:ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
  have h3 : (3:ℤ) ∣ γ 1 0 := dvd_trans (by norm_num) h12
  obtain ⟨c,hc⟩ := h3
  let δ : SL(2,ℤ) := ⟨!![γ 0 0,3*γ 0 1;c,γ 1 1], by
    have hd := γ.property
    rw [Matrix.det_fin_two, hc] at hd
    simpa [Matrix.det_fin_two, mul_assoc, mul_left_comm, mul_comm] using hd⟩
  refine ⟨δ, ?_⟩
  have hm : scale3 * (mapGL ℝ γ) = (mapGL ℝ δ) * scale3 := by
    have hmap (s : SL(2,ℤ)) (i j : Fin 2) :
        (mapGL ℝ s) i j = (s i j : ℝ) := by
      change (((mapGL ℝ s) : Matrix (Fin 2) (Fin 2) ℝ) i j) = _
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix] <;> rfl
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hmap]
    fin_cases i <;> fin_cases j <;>
      simp [scale3, δ, hc] <;> ring
  change mapGL ℝ δ = scale3 * mapGL ℝ γ * scale3⁻¹
  rw [hm, mul_assoc, mul_inv_cancel, mul_one]

private lemma gamma12_le_translate :
    Gamma0Real 12 ≤ ConjAct.toConjAct scale3⁻¹ • 𝒮ℒ := by
  intro g hg
  rw [map_inv, (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).mem_inv_pointwise_smul_iff,
    ConjAct.toConjAct_smul]
  exact conjugate3 g hg

private noncomputable def E4low : ModularForm (Gamma0Real 12) 4 :=
  restrictMF gamma12_le_SL ModularForm.E₄

private noncomputable def E4three : ModularForm (Gamma0Real 12) 4 :=
  (1/27 : ℂ) • restrictMF gamma12_le_translate (ModularForm.translate ModularForm.E₄ scale3)

private lemma E4low_apply (τ : ℍ) : E4low τ = ModularForm.E₄ τ := rfl

private lemma E4three_apply (τ : ℍ) : E4three τ = ModularForm.E₄ (scale3 • τ) := by
  change (1/27 : ℂ) * ((ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] scale3) τ = _
  have hσ (w : ℂ) : UpperHalfPlane.σ scale3 w = w := by
    have hp : 0 < scale3.det.val := by
      rw [scale3_det]
      norm_num
    rw [UpperHalfPlane.σ, if_pos hp, ContinuousAlgEquiv.refl_apply]
  have hden : UpperHalfPlane.denom scale3 (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, scale3]
  rw [ModularForm.slash_apply, hσ, scale3_det, hden]
  norm_num <;> ring

private lemma Q_scale3 (τ : ℍ) : Q ((scale3 • τ : ℍ) : ℂ) = Q (τ : ℂ)^3 := by
  rw [scale3_coe_smul]
  exact Q_scale 3 (τ : ℂ)

/-! Natural-index sums, with zero coefficients at zero for Lambert series. -/

private noncomputable def Lterm (k : ℕ) (q : ℂ) (n : ℕ) : ℂ :=
  (n:ℂ)^k * q^n / (1-q^n)

private noncomputable def sigmaSum (k : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ+, (ArithmeticFunction.sigma k (n:ℕ) : ℂ) * q^(n:ℕ)

private lemma lambertHasSum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (Lterm k q) (sigmaSum k q) := by
  have hs : Summable (Lterm k q) := by
    simpa only [Lterm] using! (summable_norm_pow_mul_geometric_div_one_sub k hq)
  have he : (∑' n : ℕ, Lterm k q n) = sigmaSum k q := by
    rw [← tsum_zero_pnat_eq_tsum_nat hs]
    simp only [Lterm, Nat.cast_zero, pow_zero, div_zero, sub_self, zero_add]
    exact tsum_pow_div_one_sub_eq_tsum_sigma hq k
  rw [← he]
  exact hs.hasSum

private lemma lambertSucc (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n+1:ℕ):ℂ)^k * q^(n+1)/(1-q^(n+1))) = sigmaSum k q := by
  have hs := lambertHasSum k hq
  have h := hs.tsum_eq
  rw [← tsum_zero_pnat_eq_tsum_nat hs.summable] at h
  have h0 : Lterm k q 0 = 0 := by simp [Lterm]
  rw [h0, zero_add, tsum_pnat_eq_tsum_succ] at h
  exact h

private noncomputable def spread3 (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n%3=0 then f (n/3) else 0

private lemma spread3_hasSum {f : ℕ → ℂ} {v : ℂ} (h : HasSum f v) :
    HasSum (spread3 f) v := by
  have hi : Function.Injective (fun n : ℕ => 3*n) := by
    intro a b hab
    change 3*a = 3*b at hab
    omega
  have hz : ∀ n ∉ Set.range (fun n : ℕ => 3*n), spread3 f n = 0 := by
    intro n hn
    have hn' : n%3 ≠ 0 := by
      intro hn'
      apply hn
      refine ⟨n/3, ?_⟩
      change 3*(n/3) = n
      omega
    simp [spread3,hn']
  have he : (spread3 f ∘ fun n : ℕ => 3*n) = f := by
    funext n
    have h0 : (3*n)%3=0 := by omega
    have h1 : (3*n)/3=n := by omega
    simp [Function.comp_def,spread3,h0,h1]
  have hh : HasSum (spread3 f ∘ fun n : ℕ => 3*n) v := by rw [he]; exact h
  exact (hi.hasSum_iff hz).mp hh

private lemma spread3_pow (f : ℕ → ℂ) (q : ℂ) (n : ℕ) :
    spread3 (fun m => f m * (q^3)^m) n = spread3 f n * q^n := by
  by_cases hn : n%3=0
  · have he : 3*(n/3)=n := by omega
    simp [spread3,hn,← pow_mul,he]
  · simp [spread3,hn]

private lemma sigmaHasSum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (ArithmeticFunction.sigma k n:ℂ)*q^n) (sigmaSum k q) :=
  hasSum_sigma_nat643 k hq

private lemma sigmaSpreadHasSum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => spread3 (fun m => (ArithmeticFunction.sigma k m : ℂ)) n * q^n)
      (sigmaSum k (q^3)) := by
  have h := spread3_hasSum (sigmaHasSum k (diskPow q hq 3 (by decide)))
  have hf : (fun n : ℕ =>
      spread3 (fun m => (ArithmeticFunction.sigma k m : ℂ)) n * q^n) =
      spread3 (fun m => (ArithmeticFunction.sigma k m : ℂ) * (q^3)^m) := by
    funext n
    exact (spread3_pow _ _ _).symm
  rw [hf]
  simpa only using! h

private noncomputable def principalTerm (q : ℂ) (n : ℕ) : ℂ :=
  (principal3 n:ℂ)*(n:ℂ)*q^n/(1-q^n)

private lemma principalTerm_eq (q : ℂ) (n : ℕ) :
    principalTerm q n = Lterm 1 q n - 3 * spread3 (Lterm 1 (q^3)) n := by
  by_cases hn : n%3=0
  · have he : 3*(n/3)=n := by omega
    have hpow : (q^3)^(n/3)=q^n := by rw [← pow_mul,he]
    have hc : (n:ℂ) = 3*((n/3:ℕ):ℂ) := by exact_mod_cast he.symm
    simp [principalTerm,principal3,spread3,Lterm,hn,hpow,hc]
    ring
  · simp [principalTerm,principal3,spread3,Lterm,hn]

private lemma principalSucc {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, principalTerm q (n+1)) = sigmaSum 1 q - 3*sigmaSum 1 (q^3) := by
  have h := (lambertHasSum 1 hq).sub
    ((spread3_hasSum (lambertHasSum 1 (diskPow q hq 3 (by decide)))).mul_left (3:ℂ))
  have hh : HasSum (principalTerm q) (sigmaSum 1 q - 3*sigmaSum 1 (q^3)) := by
    have hf : principalTerm q =
        (fun n : ℕ => Lterm 1 q n - 3 * spread3 (Lterm 1 (q^3)) n) :=
      funext (principalTerm_eq q)
    rw [hf]
    simpa only using! h
  have ht := hh.tsum_eq
  rw [← tsum_zero_pnat_eq_tsum_nat hh.summable] at ht
  have h0 : principalTerm q 0 = 0 := by simp [principalTerm]
  rw [h0,zero_add,tsum_pnat_eq_tsum_succ] at ht
  exact ht

private noncomputable def constCoeff (n : ℕ) : ℂ := if n=0 then 1 else 0
private noncomputable def aCoeff (n : ℕ) : ℂ :=
  constCoeff n + 12*((ArithmeticFunction.sigma 1 n:ℂ) -
    3*spread3 (fun m => (ArithmeticFunction.sigma 1 m:ℂ)) n)
private noncomputable def eCoeff (n : ℕ) : ℂ :=
  constCoeff n + 240*(ArithmeticFunction.sigma 3 n:ℂ)
private noncomputable def bCoeff (n : ℕ) : ℂ :=
  (eCoeff n + 9*spread3 eCoeff n)/10

private lemma constHasSum (q : ℂ) :
    HasSum (fun n => constCoeff n*q^n) 1 := by
  convert (hasSum_ite_eq (0:ℕ) (1:ℂ)) using 1
  funext n
  by_cases hn : n=0 <;> simp [constCoeff,hn]

private lemma cubicSquareValue (q : ℂ) (hq : ‖q‖ < 1) :
    cubicA q^2 = 1 + 12*(sigmaSum 1 q - 3*sigmaSum 1 (q^3)) := by
  have h := RNotes.PartI.Chapter18.Entry_18_2_9.entry_18_2_9 q hq
  change cubicA q^2 = 1 + 12*(∑' n : ℕ, principalTerm q (n+1)) at h
  rw [principalSucc hq] at h
  exact h

private lemma aHasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => aCoeff n*q^n) (cubicA q^2) := by
  rw [cubicSquareValue q hq]
  have h := (constHasSum q).add
    (((sigmaHasSum 1 hq).sub ((sigmaSpreadHasSum 1 hq).mul_left (3:ℂ))).mul_left (12:ℂ))
  have hf : (fun n : ℕ => aCoeff n*q^n) =
      (fun n : ℕ => constCoeff n*q^n + 12 *
        ((ArithmeticFunction.sigma 1 n:ℂ)*q^n -
          3*(spread3 (fun m => (ArithmeticFunction.sigma 1 m:ℂ)) n*q^n))) := by
    funext n
    unfold aCoeff
    ring
  rw [hf]
  simpa only using! h

private lemma e4Value (τ : ℍ) :
    ModularForm.E₄ τ = 1 + 240*sigmaSum 3 (Q (τ : ℂ)) := by
  have hb : bernoulli 4 = -1/30 := by norm_num [bernoulli]
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num)
    (by decide) τ
  rw [hb] at h
  norm_num [sigmaSum,Q,zpow_natCast] at h ⊢ <;>
    linear_combination h

private lemma eHasSum (τ : ℍ) :
    HasSum (fun n => eCoeff n * Q (τ:ℂ)^n) (ModularForm.E₄ τ) := by
  rw [e4Value]
  have h := (constHasSum (Q (τ:ℂ))).add ((sigmaHasSum 3 (Q_disk τ)).mul_left (240:ℂ))
  have hf : (fun n : ℕ => eCoeff n * Q (τ:ℂ)^n) =
      (fun n : ℕ => constCoeff n*Q (τ:ℂ)^n +
        240*((ArithmeticFunction.sigma 3 n:ℂ)*Q (τ:ℂ)^n)) := by
    funext n
    unfold eCoeff
    ring
  rw [hf]
  simpa only using! h

private noncomputable def rightMF : ModularForm (Gamma0Real 12) 4 :=
  (1/10 : ℂ) • (E4low + (9:ℂ) • E4three)

private lemma bHasSum (τ : ℍ) :
    HasSum (fun n => bCoeff n * Q (τ:ℂ)^n) (rightMF τ) := by
  have h3 := spread3_hasSum (eHasSum (scale3 • τ))
  rw [Q_scale3] at h3
  have h3' : HasSum (fun n => spread3 eCoeff n * Q (τ:ℂ)^n)
      (ModularForm.E₄ (scale3 • τ)) := by
    have hf : (fun n : ℕ => spread3 eCoeff n * Q (τ:ℂ)^n) =
        spread3 (fun n => eCoeff n * (Q (τ:ℂ)^3)^n) := by
      funext n
      exact (spread3_pow _ _ _).symm
    rw [hf]
    simpa only using! h3
  change HasSum _ ((1/10:ℂ)*(E4low τ + 9*E4three τ))
  rw [E4low_apply,E4three_apply]
  have h := ((eHasSum τ).add (h3'.mul_left (9:ℂ))).mul_left (1/10:ℂ)
  have hf : (fun n : ℕ => bCoeff n * Q (τ:ℂ)^n) =
      (fun n : ℕ => (1/10:ℂ) *
        (eCoeff n * Q (τ:ℂ)^n + 9*(spread3 eCoeff n * Q (τ:ℂ)^n))) := by
    funext n
    unfold bCoeff
    ring
  rw [hf]
  simpa only using! h

private lemma qParam_one (τ : ℍ) :
    Function.Periodic.qParam (1:ℝ) (τ:ℂ) = Q (τ:ℂ) := by
  simp [Function.Periodic.qParam,Q,mul_comm,mul_left_comm,mul_assoc]

private lemma aCoeff_eq (F : ModularForm (Gamma0Real 12) 2)
    (hF : ∀ τ : ℍ, F τ = cubicA (Q (τ:ℂ))^2) (n : ℕ) :
    (gamma0QExpansion F).coeff n = aCoeff n := by
  symm
  apply ModularFormClass.qExpansion_coeff_unique (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 12)
  intro τ
  rw [hF τ]
  simpa only [qParam_one,smul_eq_mul] using aHasSum (Q (τ:ℂ)) (Q_disk τ)

private lemma bCoeff_eq (n : ℕ) : (gamma0QExpansion rightMF).coeff n = bCoeff n := by
  symm
  apply ModularFormClass.qExpansion_coeff_unique (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 12)
  intro τ
  simpa only [qParam_one,smul_eq_mul] using bHasSum τ

/-! The finite Sturm calculation, using kernel reduction only on the natural divisor sums. -/
private lemma sigma1_0 : ArithmeticFunction.sigma 1 0 = 0 := by decide
private lemma sigma1_1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
private lemma sigma1_2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
private lemma sigma1_3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
private lemma sigma1_4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
private lemma sigma1_5 : ArithmeticFunction.sigma 1 5 = 6 := by decide
private lemma sigma1_6 : ArithmeticFunction.sigma 1 6 = 12 := by decide
private lemma sigma1_7 : ArithmeticFunction.sigma 1 7 = 8 := by decide
private lemma sigma1_8 : ArithmeticFunction.sigma 1 8 = 15 := by decide
private lemma sigma3_0 : ArithmeticFunction.sigma 3 0 = 0 := by decide
private lemma sigma3_1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
private lemma sigma3_2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
private lemma sigma3_3 : ArithmeticFunction.sigma 3 3 = 28 := by decide
private lemma sigma3_4 : ArithmeticFunction.sigma 3 4 = 73 := by decide
private lemma sigma3_5 : ArithmeticFunction.sigma 3 5 = 126 := by decide
private lemma sigma3_6 : ArithmeticFunction.sigma 3 6 = 252 := by decide
private lemma sigma3_7 : ArithmeticFunction.sigma 3 7 = 344 := by decide
private lemma sigma3_8 : ArithmeticFunction.sigma 3 8 = 585 := by decide

private lemma finiteCoeffs (n : ℕ) (hn : n ≤ 8) :
    (∑ i ∈ Finset.range (n+1), aCoeff i * aCoeff (n-i)) = bCoeff n := by
  interval_cases n <;>
    norm_num [aCoeff,bCoeff,eCoeff,constCoeff,spread3,Finset.sum_range_succ,
      sigma1_0, sigma1_1, sigma1_2, sigma1_3, sigma1_4, sigma1_5, sigma1_6, sigma1_7, sigma1_8, sigma3_0, sigma3_1, sigma3_2, sigma3_3, sigma3_4, sigma3_5, sigma3_6, sigma3_7, sigma3_8]

private lemma cubicFourthMF (F : ModularForm (Gamma0Real 12) 2)
    (hF : ∀ τ : ℍ, F τ = cubicA (Q (τ:ℂ))^2) :
    F.mul F = rightMF := by
  apply sturm_eq_of_coeff_eq 12 4 (by norm_num)
  intro n hn
  have hb : SturmBound 12 4 = 8 := by
    have hp : (12 : ℕ).primeFactors = {2, 3} := by
      first
      | decide
      | rw [show (12 : ℕ) = 2 * (2 * 3) by norm_num,
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
          Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)] <;> decide
    norm_num [SturmBound, Gamma0_index, gamma0Rad, hp, Finset.prod_insert]
  rw [hb] at hn
  have hmul : gamma0QExpansion (F.mul F) = gamma0QExpansion F * gamma0QExpansion F := by
    exact ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1)
      (gamma0_one_mem_strictPeriods 12) F F
  rw [hmul,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    bCoeff_eq]
  simp only [aCoeff_eq F hF]
  exact finiteCoeffs n hn

private lemma fourthAtTau (τ : ℍ) :
    cubicA (Q (τ:ℂ))^4 =
      1 + 24*sigmaSum 3 (Q (τ:ℂ)) + 216*sigmaSum 3 (Q (τ:ℂ)^3) := by
  obtain ⟨F,hF⟩ := cubicSquareMF
  have h := congrArg (fun H : ModularForm (Gamma0Real 12) 4 => H τ) (cubicFourthMF F hF)
  change F τ * F τ = (1/10:ℂ)*(E4low τ+9*E4three τ) at h
  rw [hF τ,E4low_apply,E4three_apply,e4Value τ,e4Value (scale3 • τ),Q_scale3] at h
  linear_combination h

private lemma fourthDisk (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    cubicA q^4 = 1 + 24*sigmaSum 3 q + 216*sigmaSum 3 (q^3) := by
  let τ : ℍ := ⟨Function.Periodic.invQParam (1:ℝ) q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0:ℝ)<1) hq hq0⟩
  have he : Q (τ:ℂ) = q := by
    rw [← qParam_one τ]
    exact Function.Periodic.qParam_right_inv (by norm_num : (1:ℝ) ≠ 0) hq0
  simpa only [he] using fourthAtTau τ

private lemma scaledLambert (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (3*(n+1):ℕ)^3*q^(3*(n+1))/(1-q^(3*(n+1)))) =
      27*sigmaSum 3 (q^3) := by
  rw [← lambertSucc 3 (diskPow q hq 3 (by decide)), ← tsum_mul_left]
  apply tsum_congr
  intro n
  push_cast
  rw [← pow_mul]
  ring


/-- Entry 18.2.11: `entry11` holds for all parameters. -/
theorem entry_18_2_11 (q : ℂ) : RNotes.PartI.Chapter18.entry11 q := by
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    have ha : cubicA 0=1 := by
      change (∑' p : ℤ × ℤ, (0:ℂ)^(quad p))=1
      rw [tsum_eq_single ((0,0):ℤ × ℤ)]
      · simp [quad]
      · intro p hp
        exact _root_.zero_zpow (quad p) (quadNe p hp)
    simp [ha,pow_succ]
  · have h := fourthDisk q hq hq0
    have hL : (∑' n : ℕ, (n+1:ℕ)^3*q^(n+1)/(1-q^(n+1))) = sigmaSum 3 q := by
      simpa only [Nat.cast_pow] using lambertSucc 3 hq
    rw [hL,scaledLambert q hq]
    linear_combination h

end RNotes.PartI.Chapter18.Entry_18_2_11


