-- Prove2me | Definitions.hex_61.hex_0d.Def_RNotes_PartI_Chapter18_Entry_18_2_8
-- name    : RNotes_PartI_Chapter18_Entry_18_2_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:58:16.431704+00:00
-- url     : https://prove2.me/theorems/610d158c-c57e-5bb5-88c6-13abcad50aaa
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_8
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 59 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_8 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_e1.hex_76.Def_RNotes_PartI_Chapter18_Entry_18_2_24
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.8

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.8.
The statement is the proposition `RNotes.PartI.Chapter18.entry08` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_8

open RNotes RNotes.PartI.Chapter18


open Filter
open scoped BigOperators Topology

/-! The lattice argument uses only a finite parity symmetry, rather than
unique factorization in the Eisenstein integers. -/

private abbrev Pair := ℤ × ℤ

private def N (p : Pair) : ℤ := p.1^2+p.1*p.2+p.2^2

private theorem N_nonneg (p : Pair) : 0 ≤ N p := by
  unfold N
  nlinarith only [sq_nonneg (p.1+p.2), sq_nonneg p.1, sq_nonneg p.2]

private theorem natAbs_le_sq (x : ℤ) : (x.natAbs : ℤ) ≤ x^2 := by
  cases x with
  | ofNat n =>
    change (n:ℤ) ≤ (n:ℤ)^2
    exact_mod_cast (show n ≤ n^2 by rw [pow_two]; exact Nat.le_mul_self n)
  | negSucc n =>
    change ((n+1:ℕ):ℤ) ≤ (-((n+1:ℕ):ℤ))^2
    push_cast
    nlinarith [sq_nonneg (n:ℤ), show (0:ℤ) ≤ (n:ℤ) by positivity]

private theorem geom_int (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun j : ℤ => t^j.natAbs) := by
  have h := summable_geometric_of_lt_one ht ht1
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using h

private theorem pow_anti (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {i j : ℕ} (h : i ≤ j) : t^j ≤ t^i := by
  calc
    t^j = t^i*t^(j-i) := by rw [← pow_add]; congr 1; omega
    _ ≤ t^i := mul_le_of_le_one_right (pow_nonneg ht _) (pow_le_one₀ ht ht1)

private noncomputable def w (q : ℂ) (p : Pair) : ℂ := q^(N p)

private theorem w_nat (q : ℂ) (p : Pair) : w q p = q^(N p).toNat := by
  rw [w, ← zpow_natCast, Int.toNat_of_nonneg (N_nonneg p)]

private theorem w_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (w q) := by
  let t := Real.sqrt ‖q‖
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2=‖q‖ := Real.sq_sqrt (norm_nonneg q)
  have ht1 : t < 1 := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ t+1 by positivity)
    nlinarith only [hprod,ht2,hq]
  have h := geom_int t ht ht1
  have hn : Summable (fun j : ℤ => ‖t^j.natAbs‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)] using h
  have hprod := summable_mul_of_summable_norm hn hn
  apply hprod.of_norm_bounded
  intro p
  rw [w_nat,norm_pow,← ht2,← pow_mul]
  -- The majorant is t^(|m|+|n|).
  have hbound : (p.1.natAbs:ℤ)+(p.2.natAbs:ℤ) ≤ 2*N p := by
    unfold N
    nlinarith only [natAbs_le_sq p.1,natAbs_le_sq p.2,
      sq_nonneg (p.1+p.2)]
  have hnat : p.1.natAbs+p.2.natAbs ≤ 2*(N p).toNat := by
    have hcast := Int.toNat_of_nonneg (N_nonneg p)
    exact_mod_cast (show (p.1.natAbs:ℤ)+(p.2.natAbs:ℤ) ≤
      (2:ℤ)*((N p).toNat:ℤ) by rw [hcast]; exact hbound)
  rw [← pow_add]
  exact pow_anti t ht ht1.le hnat

private noncomputable def cut (q : ℂ) (p : Pair) : ℂ :=
  if p.2%2=0 then w q p else 0

private theorem cut_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (cut q) := by
  apply (w_summable q hq).norm.of_norm_bounded
  intro p
  by_cases h : p.2%2=0 <;> simp [cut,h]

private def evenMap : Pair → Pair := fun p => (p.1-p.2,2*p.2)

private theorem evenMap_inj : Function.Injective evenMap := by
  rintro ⟨m,n⟩ ⟨u,v⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change m-n=u-v at h1
  change 2*n=2*v at h2
  have hn : n=v := by omega
  have hm : m=u := by omega
  simp [hm,hn]

private def evenEquiv : Pair ≃ {p : Pair // p.2%2=0} where
  toFun p := ⟨evenMap p, by change (2*p.2)%2=0; omega⟩
  invFun p := (p.val.1+p.val.2/2,p.val.2/2)
  left_inv p := by
    rcases p with ⟨m,n⟩
    change (m-n+(2*n)/2,(2*n)/2)=(m,n)
    apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨⟨m,n⟩,hn⟩
    change n%2=0 at hn
    apply Subtype.ext
    change (m+n/2-n/2,2*(n/2))=(m,n)
    apply Prod.ext <;> dsimp <;> omega

private theorem even_term (q : ℂ) (hq0 : q ≠ 0) (p : Pair) :
    w q (evenMap p) = q^(p.1^2)*(q^3)^(p.2^2) := by
  have hN : N (evenMap p)=p.1^2+3*p.2^2 := by
    unfold N evenMap
    dsimp only
    ring
  rw [w,hN,zpow_add₀ hq0,zpow_mul]
  norm_num <;> exact Or.inl rfl

private theorem cut_tsum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' p : Pair, cut q p)=phi q*phi (q^3) := by
  have hsub :
      (∑' p : {p : Pair // p.2%2=0}, w q p.val) =
        ∑' p : Pair, cut q p := by
    change (∑' p : {p | p.2%2=0}, w q p.val) = _
    rw [tsum_subtype]
    apply tsum_congr
    intro p
    by_cases h : p.2%2=0 <;>
      simp only [cut,Set.indicator,Set.mem_setOf_eq,h,if_true,if_false]
  have hs : Summable (fun p : Pair => q^(p.1^2)*(q^3)^(p.2^2)) :=
    ((w_summable q hq).comp_injective evenMap_inj).congr
      (even_term q hq0)
  calc
    _ = ∑' p : {p : Pair // p.2%2=0}, w q p.val := hsub.symm
    _ = ∑' p : Pair, w q (evenMap p) :=
      (evenEquiv.tsum_eq (fun p => w q p.val)).symm
    _ = ∑' p : Pair, q^(p.1^2)*(q^3)^(p.2^2) :=
      tsum_congr (even_term q hq0)
    _ = ∑' m : ℤ, ∑' n : ℤ, q^(m^2)*(q^3)^(n^2) := hs.tsum_prod
    _ = _ := by
      unfold phi
      simp_rw [tsum_mul_left]
      rw [tsum_mul_right]

private def swapE : Pair ≃ Pair := Equiv.prodComm ℤ ℤ

private def flipE : Pair ≃ Pair where
  toFun p := (p.1,-p.1-p.2)
  invFun p := (p.1,-p.1-p.2)
  left_inv p := by rcases p with ⟨m,n⟩; apply Prod.ext <;> dsimp <;> ring
  right_inv p := by rcases p with ⟨m,n⟩; apply Prod.ext <;> dsimp <;> ring

private noncomputable def orbit (q : ℂ) (p : Pair) : ℂ :=
  cut q p+cut q (swapE p)+cut q (flipE p)

private theorem orbit_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (orbit q) := by
  have hs := cut_summable q hq
  have h1 : Summable (fun p : Pair => cut q (swapE p)) :=
    (swapE.summable_iff (f := cut q)).mpr hs
  have h2 : Summable (fun p : Pair => cut q (flipE p)) :=
    (flipE.summable_iff (f := cut q)).mpr hs
  exact (hs.add h1).add h2

private theorem orbit_tsum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' p : Pair, orbit q p)=3*(phi q*phi (q^3)) := by
  have hs := cut_summable q hq
  have h1 : Summable (fun p : Pair => cut q (swapE p)) :=
    (swapE.summable_iff (f := cut q)).mpr hs
  have h2 : Summable (fun p : Pair => cut q (flipE p)) :=
    (flipE.summable_iff (f := cut q)).mpr hs
  unfold orbit
  rw [(hs.add h1).tsum_add h2,hs.tsum_add h1,
    swapE.tsum_eq,flipE.tsum_eq,cut_tsum q hq hq0]
  ring

private theorem orbit_expand (q : ℂ) (m n : ℤ) :
    orbit q (m,n)=
      (if n%2=0 then w q (m,n) else 0)+
      (if m%2=0 then w q (m,n) else 0)+
      (if (-m-n)%2=0 then w q (m,n) else 0) := by
  have h1 : w q (n,m)=w q (m,n) := by
    unfold w N
    congr 1 <;> ring
  have h2 : w q (m,-m-n)=w q (m,n) := by
    unfold w N
    congr 1 <;> ring
  change (if n%2=0 then w q (m,n) else 0)+
    (if m%2=0 then w q (n,m) else 0)+
    (if (-m-n)%2=0 then w q (m,-m-n) else 0)=_
  rw [h1,h2]

private theorem N_mod_two (m n : ℤ) :
    N (m,n)%2=((m%2)^2+(m%2)*(n%2)+(n%2)^2)%2 := by
  change (m^2+m*n+n^2)%2=_
  simp only [pow_two]
  calc
    _ = ((m*m)%2+(m*n)%2+(n*n)%2)%2 := by omega
    _ = _ := by
      have hm : (m*m)%2=((m%2)*(m%2))%2 := by rw [Int.mul_emod]
      have hn : (n*n)%2=((n%2)*(n%2))%2 := by rw [Int.mul_emod]
      have hmn : (m*n)%2=((m%2)*(n%2))%2 := by rw [Int.mul_emod]
      rw [hm,hn,hmn]
      omega

private theorem negOne_mod_two (k : ℤ) :
    (-1:ℂ)^k=(-1:ℂ)^(k%2) := by
  have hk : k=2*(k/2)+k%2 := by omega
  have he : (-1:ℂ)^(2*(k/2))=1 := by
    rw [zpow_mul]
    norm_num
  calc
    _ = (-1:ℂ)^(2*(k/2)+k%2) := congrArg (fun j : ℤ => (-1:ℂ)^j) hk
    _ = _ := by rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),he,one_mul]

private theorem w_neg (q : ℂ) (p : Pair) :
    w (-q) p=(-1:ℂ)^(N p%2)*w q p := by
  unfold w
  calc
    (-q)^(N p) = ((-1:ℂ)*q)^(N p) := by rw [neg_one_mul]
    _ = _ := by rw [mul_zpow,negOne_mod_two]

/-- Each nonzero parity class is met once by the three even-coordinate
cuts; the zero parity class is met three times. The sign of the
quadratic form distinguishes exactly these two cases. -/
private theorem orbit_point (q : ℂ) (p : Pair) :
    3*w q p=2*orbit q p-orbit (-q) p := by
  rcases p with ⟨m,n⟩
  rw [orbit_expand,orbit_expand,w_neg,N_mod_two]
  have hf : (-m-n)%2=(m%2+n%2)%2 := by omega
  rw [hf]
  have hm : m%2=0 ∨ m%2=1 := by omega
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hm with hm|hm <;> rcases hn with hn|hn <;>
    rw [hm,hn] <;> norm_num <;> ring

private theorem cubic_theta_parity (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    cubicA q=2*(phi q*phi (q^3))-phi (-q)*phi ((-q)^3) := by
  have hn : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have h := calc
    3*(∑' p : Pair,w q p) = ∑' p : Pair,3*w q p := by rw [tsum_mul_left]
    _ = ∑' p : Pair,(2*orbit q p-orbit (-q) p) := tsum_congr (orbit_point q)
    _ = 2*(∑' p : Pair,orbit q p)-(∑' p : Pair,orbit (-q) p) := by
      rw [((orbit_summable q hq).mul_left 2).tsum_sub
        (orbit_summable (-q) hn),tsum_mul_left]
    _ = 2*(3*(phi q*phi (q^3)))-3*(phi (-q)*phi ((-q)^3)) := by
      rw [orbit_tsum q hq hq0,orbit_tsum (-q) hn (neg_ne_zero.mpr hq0)]
  change 3*cubicA q=_ at h
  linear_combination (1/3:ℂ)*h

/-! ## Lambert series arithmetic

Use unshifted indices, whose zero terms vanish. All decompositions are
identities of absolutely summable series. -/

private noncomputable def L (q : ℂ) (n : ℕ) : ℂ :=
  (chi3 n:ℂ)*q^n/(1-q^n)

private noncomputable def U (q : ℂ) (n : ℕ) : ℂ :=
  (chi3 n:ℂ)*q^n/(1+q^n)

private noncomputable def T (q : ℂ) (n : ℕ) : ℂ :=
  (chi3 n:ℂ)*q^n/(1+(-q)^n)

private noncomputable def LL (q : ℂ) : ℂ := ∑' n : ℕ,L q n
private noncomputable def UU (q : ℂ) : ℂ := ∑' n : ℕ,U q n
private noncomputable def TT (q : ℂ) : ℂ := ∑' n : ℕ,T q n

private theorem chi_norm (n : ℕ) : ‖(chi3 n:ℂ)‖ ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

private theorem chi_double (n : ℕ) : chi3 (2*n) = -chi3 n := by
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn|hn|hn
  · have h : (2*n)%3=0 := by omega
    simp [chi3,hn,h]
  · have h : (2*n)%3=2 := by omega
    simp [chi3,hn,h]
  · have h : (2*n)%3=1 := by omega
    simp [chi3,hn,h]

private theorem diskPow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem den_minus (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    1-q^n ≠ 0 := by
  intro h
  have hp := diskPow q hq n hn
  rw [(sub_eq_zero.mp h).symm,norm_one] at hp
  exact (lt_irrefl 1) hp

private theorem den_plus (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    1+q^n ≠ 0 := by
  intro h
  have hp := diskPow q hq n hn
  have he : q^n = -1 := by linear_combination h
  rw [he,norm_neg,norm_one] at hp
  exact (lt_irrefl 1) hp

private theorem L_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (L q) := by
  have hs : Summable (fun n : ℕ => q^n/(1-q^n)) := by
    simpa using
      (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)
  apply hs.norm.of_norm_bounded
  intro n
  rw [L,mul_div_assoc,norm_mul]
  calc
    _ ≤ 1*‖q^n/(1-q^n)‖ :=
      mul_le_mul_of_nonneg_right (chi_norm n) (norm_nonneg _)
    _ = _ := one_mul _

private theorem U_point (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    U q n=L q n-2*L (q^2) n := by
  by_cases hn : n=0
  · subst n
    simp [U,L,chi3]
  · have h1 := den_minus q hq n hn
    have h2 := den_plus q hq n hn
    have h3 := den_minus (q^2) (diskPow q hq 2 (by decide)) n hn
    have he : (q^2)^n=(q^n)^2 := by
      calc
        _ = q^(2*n) := (pow_mul q 2 n).symm
        _ = q^(n*2) := by rw [Nat.mul_comm]
        _ = _ := pow_mul q n 2
    rw [he] at h3
    simp only [U,L,he]
    field_simp [h1,h2,h3] <;> ring

private theorem U_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (U q) :=
  ((L_summable q hq).sub ((L_summable (q^2)
    (diskPow q hq 2 (by decide))).mul_left 2)).congr
      (fun n => (U_point q hq n).symm)

private theorem UU_eq (q : ℂ) (hq : ‖q‖ < 1) :
    UU q=LL q-2*LL (q^2) := by
  unfold UU LL
  calc
    _ = ∑' n : ℕ,(L q n-2*L (q^2) n) := tsum_congr (U_point q hq)
    _ = _ := by
      rw [(L_summable q hq).tsum_sub ((L_summable (q^2)
        (diskPow q hq 2 (by decide))).mul_left 2),tsum_mul_left]

private noncomputable def evens (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n%2=0 then f n else 0

private theorem evens_summable {f : ℕ → ℂ} (hf : Summable f) :
    Summable (evens f) := by
  apply hf.norm.of_norm_bounded
  intro n
  by_cases h : n%2=0 <;> simp [evens,h]

private theorem evens_tsum {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ,evens f n)=∑' n : ℕ,f (2*n) := by
  have hg := evens_summable hf
  have he : Summable (fun n : ℕ => evens f (2*n)) :=
    hg.comp_injective (by
      intro i j h
      change 2*i=2*j at h
      omega)
  have ho : Summable (fun n : ℕ => evens f (2*n+1)) :=
    hg.comp_injective (by
      intro i j h
      change 2*i+1=2*j+1 at h
      omega)
  have heq (n : ℕ) : evens f (2*n)=f (2*n) := by
    simp [evens,show (2*n)%2=0 by omega]
  have hoq (n : ℕ) : evens f (2*n+1)=0 := by
    simp [evens,show (2*n+1)%2≠0 by omega]
  calc
    _ = (∑' n : ℕ,evens f (2*n))+(∑' n : ℕ,evens f (2*n+1)) :=
      (tsum_even_add_odd he ho).symm
    _ = _ := by simp only [heq,hoq,tsum_zero,add_zero]

private theorem L_double (q : ℂ) (n : ℕ) :
    L q (2*n)= -L (q^2) n := by
  unfold L
  rw [chi_double,Int.cast_neg,pow_mul]
  ring

private theorem U_double (q : ℂ) (n : ℕ) :
    U q (2*n)= -U (q^2) n := by
  unfold U
  rw [chi_double,Int.cast_neg,pow_mul]
  ring

private theorem even_L (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ,evens (L q) n)= -LL (q^2) := by
  rw [evens_tsum (L_summable q hq)]
  calc
    _ = ∑' n : ℕ,(-L (q^2) n) := tsum_congr (L_double q)
    _ = _ := by rw [tsum_neg,LL]

private theorem even_U (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ,evens (U q) n)= -UU (q^2) := by
  rw [evens_tsum (U_summable q hq)]
  calc
    _ = ∑' n : ℕ,(-U (q^2) n) := tsum_congr (U_double q)
    _ = _ := by rw [tsum_neg,UU]

private theorem neg_pow_parity (q : ℂ) (n : ℕ) :
    (-q)^n=if n%2=0 then q^n else -q^n := by
  have hk : n=2*(n/2)+n%2 := by omega
  have hsign : (-1:ℂ)^n=(-1:ℂ)^(n%2) := by
    calc
      _ = (-1:ℂ)^(2*(n/2)+n%2) :=
        congrArg (fun j : ℕ => (-1:ℂ)^j) hk
      _ = _ := by
        rw [pow_add,pow_mul]
        norm_num
  rw [show -q=(-1:ℂ)*q by ring, mul_pow,hsign]
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hn with hn|hn <;> simp [hn]

private theorem T_point (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    T q n=L q n-2*evens (L (q^2)) n := by
  by_cases hn : n%2=0
  · have h : T q n=U q n := by
      simp only [T,U,neg_pow_parity,if_pos hn]
    rw [h,U_point q hq,evens,if_pos hn]
  · simp only [T,neg_pow_parity,if_neg hn,evens,mul_zero,sub_zero,L,← sub_eq_add_neg]

private theorem T_neg_point (q : ℂ) (n : ℕ) :
    T (-q) n=2*evens (U q) n-U q n := by
  unfold T
  rw [neg_neg,neg_pow_parity]
  by_cases hn : n%2=0 <;> simp [evens,U,hn] <;> ring

private theorem T_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (T q) :=
  ((L_summable q hq).sub ((evens_summable (L_summable (q^2)
    (diskPow q hq 2 (by decide)))).mul_left 2)).congr
      (fun n => (T_point q hq n).symm)

private theorem TT_eq (q : ℂ) (hq : ‖q‖ < 1) :
    TT q=LL q+2*LL (q^4) := by
  have h2 := diskPow q hq 2 (by decide)
  unfold TT
  calc
    _ = ∑' n : ℕ,(L q n-2*evens (L (q^2)) n) :=
      tsum_congr (T_point q hq)
    _ = LL q-2*(∑' n : ℕ,evens (L (q^2)) n) := by
      rw [(L_summable q hq).tsum_sub
        ((evens_summable (L_summable (q^2) h2)).mul_left 2),tsum_mul_left,LL]
    _ = _ := by rw [even_L (q^2) h2,show (q^2)^2=q^4 by ring]; ring

private theorem TT_neg_eq (q : ℂ) (hq : ‖q‖ < 1) :
    TT (-q)= -LL q+4*LL (q^4) := by
  have h2 := diskPow q hq 2 (by decide)
  unfold TT
  calc
    _ = ∑' n : ℕ,(2*evens (U q) n-U q n) :=
      tsum_congr (T_neg_point q)
    _ = 2*(∑' n : ℕ,evens (U q) n)-UU q := by
      rw [((evens_summable (U_summable q hq)).mul_left 2).tsum_sub
        (U_summable q hq),tsum_mul_left,UU]
    _ = _ := by
      rw [even_U q hq,UU_eq (q^2) h2,UU_eq q hq,
        show (q^2)^2=q^4 by ring]
      ring

private theorem TT_shift (q : ℂ) (hq : ‖q‖ < 1) :
    TT q = ∑' n : ℕ,((chi3 (n+1):ℂ)*q^(n+1)/(1+(-q)^(n+1))) := by
  unfold TT
  rw [(T_summable q hq).tsum_eq_zero_add]
  have hz : T q 0=0 := by simp [T,chi3]
  rw [hz,zero_add] <;> rfl

private theorem LL_shift (q : ℂ) (hq : ‖q‖ < 1) :
    LL q = ∑' n : ℕ,((chi3 (n+1):ℂ)*q^(n+1)/(1-q^(n+1))) := by
  unfold LL
  rw [(L_summable q hq).tsum_eq_zero_add]
  have hz : L q 0=0 := by simp [L,chi3]
  rw [hz,zero_add] <;> rfl

private theorem cubic_zero : cubicA 0=1 := by
  unfold cubicA
  change (∑' p : Pair,w 0 p)=1
  rw [tsum_eq_single ((0,0):Pair)]
  · norm_num [w,N]
  · intro p hp
    have hn : N p ≠ 0 := by
      intro hz
      have h : p.1^2+p.2^2 ≤ 0 := by
        unfold N at hz
        nlinarith only [hz,sq_nonneg (p.1+p.2)]
      have h1 : p.1^2=0 :=
        le_antisymm (by nlinarith only [h,sq_nonneg p.2]) (sq_nonneg _)
      have h2 : p.2^2=0 :=
        le_antisymm (by nlinarith only [h,sq_nonneg p.1]) (sq_nonneg _)
      apply hp
      exact Prod.ext (eq_zero_of_pow_eq_zero h1) (eq_zero_of_pow_eq_zero h2)
    simp [w,zero_zpow,hn]


/-- Entry 18.2.8: `entry08` holds for all parameters. -/
theorem entry_18_2_8 (q : ℂ) : RNotes.PartI.Chapter18.entry08 q := by
  unfold entry08
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    rw [cubic_zero]
    simp [pow_succ]
  · have hn : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
    have hpos := RNotes.PartI.Chapter18.Entry_18_2_24.entry_18_2_24 q hq
    have hneg := RNotes.PartI.Chapter18.Entry_18_2_24.entry_18_2_24 (-q) hn
    change phi q*phi (q^3)=1+2*(∑' n : ℕ,
      ((chi3 (n+1):ℂ)*q^(n+1)/(1+(-q)^(n+1)))) at hpos
    change phi (-q)*phi ((-q)^3)=1+2*(∑' n : ℕ,
      ((chi3 (n+1):ℂ)*(-q)^(n+1)/(1+(-(-q))^(n+1)))) at hneg
    rw [← TT_shift q hq,TT_eq q hq] at hpos
    rw [← TT_shift (-q) hn,TT_neg_eq q hq] at hneg
    rw [← LL_shift q hq,cubic_theta_parity q hq hq0,hpos,hneg]
    ring

end RNotes.PartI.Chapter18.Entry_18_2_8


