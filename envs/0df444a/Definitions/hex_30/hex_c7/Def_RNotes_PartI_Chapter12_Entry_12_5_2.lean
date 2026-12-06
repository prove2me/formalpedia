-- Prove2me | Definitions.hex_30.hex_c7.Def_RNotes_PartI_Chapter12_Entry_12_5_2
-- name    : RNotes_PartI_Chapter12_Entry_12_5_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:42:08.326853+00:00
-- url     : https://prove2.me/theorems/30c72187-371f-5db5-8217-531fc094d011
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_5_2
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_5_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_5_2 of the rnote repository at 10f18208.

import Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
import Definitions.hex_f8.hex_76.Def_RNotes_PartI_Chapter12_Entry_12_3_2
import Definitions.hex_6b.hex_71.Def_RNotes_PartI_Chapter12_Entry_12_5_1
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.5.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.5.2.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_5_2` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_5_2

open RNotes RNotes.PartI.Chapter12
open Filter
open scoped Topology BigOperators

noncomputable section

private abbrev F (a b : ℂ) (n : ℕ) := Upstream.finiteQPoch a b n
private abbrev P (a b : ℂ) := qPochhammerInfinity a b
private abbrev T := qBinomialTerm
private abbrev B := qBinomialSeries

private theorem disk_sq {q : ℂ} (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private theorem disk_shift {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (n : ℕ) : ‖a*b^n‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc
    ‖a‖ * ‖b‖^n ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left
        (pow_le_one₀ (norm_nonneg b) hb.le) (norm_nonneg a)
    _ < 1 := by simpa using ha

private theorem F0 (b : ℂ) (n : ℕ) : F 0 b n = 1 := by
  induction n with
  | zero => simp [F]
  | succ n ih => simp [F, Upstream.finiteQPoch_succ, ih]

private theorem P0 (b : ℂ) : P 0 b = 1 := by
  simp [P, qPochhammerInfinity, qPochhammerFactor]

private theorem T0 (b z : ℂ) (n : ℕ) : T 0 b z n = z^n / F b b n := by
  simp [T, qBinomialTerm, qBinomialCoefficient, F0, div_eq_mul_inv, mul_comm]

private theorem F_even (a b : ℂ) (n : ℕ) :
    F a b (2*n) = F a (b^2) n * F (a*b) (b^2) n :=
  finiteQPoch_even_odd a b n

private theorem F_pair (a b : ℂ) (n : ℕ) :
    F a b n * F (-a) b n = F (a^2) (b^2) n :=
  finiteQPoch_mul_neg a b n

private theorem F_succ (a b : ℂ) (n : ℕ) :
    F a b (n+1) = F a b n * (1-a*b^n) :=
  Upstream.finiteQPoch_succ a b n

private theorem P_shift (a b : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    P a b = F a b n * P (a*b^n) b :=
  qPochhammerInfinity_eq_finite_mul_shift a b hb n

private theorem P_pair (a b : ℂ) (hb : ‖b‖ < 1) :
    P a b * P (-a) b = P (a^2) (b^2) :=
  qPochhammerInfinity_mul_neg a b hb

private theorem P_even (a b : ℂ) (hb : ‖b‖ < 1) :
    P a b = P a (b^2) * P (a*b) (b^2) :=
  qPochhammerInfinity_even_odd a b hb

private theorem B_eval (a b z : ℂ) (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) :
    B a b z = P (a*z) b / P z b :=
  qBinomialTheorem a b z hb hz

private theorem T_eval (a b z : ℂ) (n : ℕ) :
    T a b z n = F a b n / F b b n * z^n := rfl

private theorem F_ne (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (n : ℕ) :
    F a b n ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one a b ha hb n

private theorem P_ne (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    P a b ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_norm_lt_one a b ha hb

private theorem pairSummable {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1*g p.2) := by
  have hm := hf.norm.mul_of_nonneg hg.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact hm.of_norm_bounded (fun p => by rw [norm_mul])

private theorem pairTsum {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    (∑' p : ι × κ, f p.1*g p.2) = (∑' i, f i)*(∑' j, g j) := by
  calc
    _ = ∑' i : ι, ∑' j : κ, f i*g j := (pairSummable hf hg).tsum_prod
    _ = ∑' i : ι, f i*(∑' j, g j) := by
      apply tsum_congr
      intro i
      rw [tsum_mul_left]
    _ = _ := by rw [tsum_mul_right]

private theorem binSwap (a b Q R z t r : ℂ)
    (hQ : ‖Q‖ < 1) (hR : ‖R‖ < 1)
    (hz : ‖z‖ < 1) (ht : ‖t‖ < 1) (hr : ‖r‖ ≤ 1) :
    (∑' n : ℕ, T a Q z n * B b R (t*r^n)) =
      ∑' m : ℕ, T b R t m * B a Q (z*r^m) := by
  let f : ℕ × ℕ → ℂ := fun p =>
    T a Q z p.1 * T b R t p.2 * r^(p.1*p.2)
  have hf : Summable f := by
    apply (pairSummable (qBinomialSeries_summable a Q z hQ hz)
      (qBinomialSeries_summable b R t hR ht)).norm.of_norm_bounded
    intro p
    change ‖T a Q z p.1*T b R t p.2*r^(p.1*p.2)‖ ≤
      ‖T a Q z p.1*T b R t p.2‖
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg r) hr)
  have hf' : Summable (fun p : ℕ × ℕ => f (p.2,p.1)) :=
    hf.comp_injective (Equiv.prodComm ℕ ℕ).injective
  calc
    _ = ∑' n : ℕ, ∑' m : ℕ, f (n,m) := by
      apply tsum_congr
      intro n
      rw [B, qBinomialSeries, ← tsum_mul_left]
      apply tsum_congr
      intro m
      dsimp [f]
      simp only [T, qBinomialTerm, mul_pow, ← pow_mul]
      ring
    _ = ∑' p : ℕ × ℕ, f p := hf.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, f (p.2,p.1) :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq f).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, f (n,m) := hf'.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro m
      rw [B, qBinomialSeries, ← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [f]
      simp only [T, qBinomialTerm, mul_pow, ← pow_mul]
      rw [Nat.mul_comm m n]
      ring

private def lam (q Q R : ℂ) : ℂ :=
  ∑' n : ℕ, F (-q) q (2*n) * q^(n+1) / F (-Q) R (n+1)

private def alpha (Q R : ℂ) : ℂ :=
  ∑' n : ℕ, F (-R) R n * Q^(n+1) / F Q R (n+1)

private theorem lambda_double (q Q R S : ℂ)
    (hq : ‖q‖ < 1) (hQe : q^2 = Q) (hRe : Q^2 = R) (hSe : R^2 = S) :
    lam q Q R = q * P S S *
      (∑' n : ℕ, q^n / (F Q Q n * P (R*R^n) S)) := by
  have hQ : ‖Q‖ < 1 := hQe ▸ disk_sq hq
  have hR : ‖R‖ < 1 := hRe ▸ disk_sq hQ
  have hS : ‖S‖ < 1 := hSe ▸ disk_sq hR
  have hnQ : ‖-Q‖ < 1 := by simpa using hQ
  have hnR : ‖-R‖ < 1 := by simpa using hR
  have hprod := P_pair R R hR
  rw [hSe] at hprod
  have hfirst : lam q Q R = (q * (P R R / P (-Q) R)) *
      (∑' n : ℕ, T (-q) Q q n * B (-Q) R (R*R^n)) := by
    unfold lam
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [B_eval (-Q) R (R*R^n) hR (disk_shift hR hR n), T_eval]
    have h1 := P_shift R R hR n
    have h2 := P_shift (-Q) R hR (n+1)
    have he : (-Q)*R^(n+1) = (-Q)*(R*R^n) := by rw [pow_succ']
    rw [he] at h2
    have hF := F_pair Q Q n
    rw [hRe] at hF
    rw [F_even (-q) q n, hQe, show -q*q = -Q by rw [← hQe]; ring]
    rw [h1, h2, ← hF, pow_succ q]
    have d1 := F_ne Q Q hQ hQ n
    have d2 := F_ne (-Q) R hnQ hR (n+1)
    have d3 := P_ne (R*R^n) R (disk_shift hR hR n) hR
    have d4 := P_ne ((-Q)*(R*R^n)) R
      (by rw [← he]; exact disk_shift hnQ hR (n+1)) hR
    have d4' : P (-(Q * R * R^n)) R ≠ 0 := by
      rw [show -(Q * R * R^n) = (-Q)*(R*R^n) by ring]
      exact d4
    field_simp [d1,d2,d3,d4] <;> ring_nf <;>
      field_simp [d4'] <;> ring
  rw [hfirst, binSwap (-q) (-Q) Q R q R R hQ hR hq hR hR.le]
  have hsecond : (q * (P R R / P (-Q) R)) *
      (∑' n : ℕ, T (-Q) R R n * B (-q) Q (q*R^n)) =
      q * P S S * (∑' n : ℕ, T 0 S R n * B 0 Q (q*R^n)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [B_eval (-q) Q (q*R^n) hQ (disk_shift hq hR n),
      B_eval 0 Q (q*R^n) hQ (disk_shift hq hR n), zero_mul, P0, T0, T_eval]
    have hs1 := P_even (-Q*R^n) Q hQ
    rw [hRe, show (-Q*R^n)*Q = -R*R^n by rw [← hRe]; ring] at hs1
    rw [show -q*(q*R^n) = -Q*R^n by rw [← hQe]; ring, hs1]
    have hs2 := P_shift (-Q) R hR n
    have hs3 := P_shift (-R) R hR n
    have hs4 := F_pair R R n
    rw [hSe] at hs4
    have d2 := F_ne R R hR hR n
    have d4 := P_ne (q*R^n) Q (disk_shift hq hR n) hQ
    have d5 := F_ne (-R) R hnR hR n
    have d6 := F_ne (-Q) R hnQ hR n
    have d8 := P_ne (-Q*R^n) R (disk_shift hnQ hR n) hR
    have d8' : P (-(R^n * Q)) R ≠ 0 := by
      rw [show -(R^n * Q) = -Q*R^n by ring]
      exact d8
    rw [hs2, ← hprod, ← hs4, hs3]
    field_simp [d2,d4,d5,d6,d8] <;> ring_nf <;>
      field_simp [d8'] <;> ring
  rw [hsecond, ← binSwap 0 0 Q S q R R hQ hS hq hR hR.le]
  apply congrArg (fun z : ℂ => q * P S S * z)
  apply tsum_congr
  intro n
  rw [T0, B_eval 0 S (R*R^n) hS (disk_shift hR hR n), zero_mul, P0]
  simp only [div_eq_mul_inv]
  ring

private def natParity : Fin 2 × ℕ ≃ ℕ where
  toFun p := 2*p.2+p.1.val
  invFun n := (⟨n%2, Nat.mod_lt _ (by decide)⟩, n/2)
  left_inv p := by
    rcases p with ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (2*n+i.val)%2=i.val
      omega
    · change (2*n+i.val)/2=n
      omega
  right_inv n := by
    change 2*(n/2)+n%2=n
    omega

private theorem lambda_split (q Q R S : ℂ)
    (hq : ‖q‖ < 1) (hQe : q^2 = Q) (hRe : Q^2 = R) (hSe : R^2 = S) :
    lam q Q R = alpha Q R + q*P S S*P (-R) R/(P R S*P Q R) := by
  have hQ : ‖Q‖ < 1 := hQe ▸ disk_sq hq
  have hR : ‖R‖ < 1 := hRe ▸ disk_sq hQ
  have hS : ‖S‖ < 1 := hSe ▸ disk_sq hR
  have hnR : ‖-R‖ < 1 := by simpa using hR
  have hnQ : ‖-Q‖ < 1 := by simpa using hQ
  let f : ℕ → ℂ := fun n => q*P S S * (q^n / (F Q Q n * P (R*R^n) S))
  have he (n : ℕ) : f (2*n) =
      (q*P S S/P R S) * T (-Q) R Q n := by
    change q*P S S*(q^(2*n)/(F Q Q (2*n)*P (R*R^(2*n)) S)) = _
    have hs := P_shift R S hS n
    have hp := F_pair Q R n
    rw [hRe,hSe] at hp
    rw [F_even Q Q n,hRe, show Q*Q=R by rw [← hRe]; ring]
    rw [show q^(2*n)=Q^n by rw [pow_mul,hQe],
      show R^(2*n)=S^n by rw [pow_mul,hSe]]
    rw [hs, ← hp, T_eval]
    have d1 := F_ne Q R hQ hR n
    have d2 := F_ne R R hR hR n
    have d3 := F_ne (-Q) R hnQ hR n
    have d4 := P_ne (R*S^n) S (disk_shift hR hS n) hS
    field_simp [d1,d2,d3,d4] <;> ring
  have ho (n : ℕ) : f (2*n+1) =
      F (-R) R n*Q^(n+1)/F Q R (n+1) := by
    change q*P S S*(q^(2*n+1)/(F Q Q (2*n+1)*P (R*R^(2*n+1)) S)) = _
    have hs := P_shift S S hS n
    have hp := F_pair R R n
    rw [hSe] at hp
    have hh : F Q Q (2*n+1)=F Q R (n+1)*F R R n := by
      rw [F_succ Q Q (2*n), F_even Q Q n, hRe,
        show Q*Q=R by rw [← hRe]; ring,
        show Q^(2*n)=R^n by rw [pow_mul,hRe], F_succ Q R n]
      ring
    have hpower : q*q^(2*n+1)=Q^(n+1) := by
      rw [pow_succ q (2*n), pow_mul q 2 n, hQe, pow_succ Q n, ← hQe]
      ring
    have htail : R*R^(2*n+1)=S*S^n := by
      rw [pow_succ R (2*n), pow_mul R 2 n, hSe]
      rw [← hSe]
      ring
    rw [hh,htail,hs,← hp]
    have d1 := F_ne Q R hQ hR (n+1)
    have d2 := F_ne R R hR hR n
    have d3 := P_ne (S*S^n) S (disk_shift hS hS n) hS
    calc
      _ = (q*q^(2*n+1))*F (-R) R n/F Q R (n+1) := by
        field_simp [d1,d2,d3] <;> ring
      _ = _ := by rw [hpower]; ring
  have hEs : Summable (fun n : ℕ => f (2*n)) :=
    ((qBinomialSeries_summable (-Q) R Q hR hQ).mul_left
      (q*P S S/P R S)).congr fun n => (he n).symm
  have hOs : Summable (fun n : ℕ => f (2*n+1)) := by
    have htA := tendsto_finiteQPoch_atTop (-R) R hR
    have htD := tendsto_finiteQPoch_atTop Q R hR
    have hd := P_ne Q R hQ hR
    have htD' : Tendsto (fun n : ℕ => F Q R (n+1)) atTop (𝓝 (P Q R)) :=
      htD.comp (tendsto_add_atTop_nat 1)
    have hh := PF.summable_pow_mul_of_tendsto hQ
      (k := fun n => n+1) (fun n => by change n ≤ n+1; omega) (htA.div htD' hd)
    apply hh.congr
    intro n
    change Q^(n+1)*(F (-R) R n/F Q R (n+1)) = f (2*n+1)
    rw [ho]
    ring
  have hnorm : Summable (fun p : Fin 2 × ℕ => ‖f (natParity p)‖) := by
    apply (summable_prod_of_nonneg (f := fun p : Fin 2 × ℕ => ‖f (natParity p)‖)
      (fun p => norm_nonneg _)).2
    constructor
    · intro i
      fin_cases i
      · change Summable (fun n : ℕ => ‖f (2*n+0)‖)
        simpa only [add_zero] using hEs.norm
      · change Summable (fun n : ℕ => ‖f (2*n+1)‖)
        exact hOs.norm
    · exact (hasSum_fintype _).summable
  have hcomp : Summable (fun p : Fin 2 × ℕ => f (natParity p)) :=
    hnorm.of_norm_bounded (fun _ => le_rfl)
  have hE : (∑' n : ℕ, f (2*n)) =
      q*P S S*P (-R) R/(P R S*P Q R) := by
    rw [tsum_congr he,tsum_mul_left]
    change (q*P S S/P R S)*B (-Q) R Q = _
    rw [B_eval (-Q) R Q hR hQ,
      show -Q*Q = -R by rw [← hRe]; ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hO : (∑' n : ℕ, f (2*n+1)) = alpha Q R :=
    tsum_congr ho
  rw [lambda_double q Q R S hq hQe hRe hSe,← tsum_mul_left]
  change (∑' n : ℕ, f n) = _
  rw [← natParity.tsum_eq f,hcomp.tsum_prod,tsum_fintype,Fin.sum_univ_two]
  change (∑' n : ℕ, f (2*n+0)) + (∑' n : ℕ, f (2*n+1)) = _
  simp only [add_zero]
  rw [hE,hO]
  ring

private theorem phi_term (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    ramanujanThetaTerm q q n = q^(n^2) := by
  rw [thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring),
    div_self hq0,one_zpow,one_mul]

private theorem phi_sum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (fun n : ℤ => q^(n^2)) := by
  have hs := thetaSummable_of_norm_mul_lt_one q q
    (by rw [← pow_two]; exact disk_sq hq)
  exact hs.congr (phi_term q hq0)

private theorem phi_prod (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q = P (-q) (q^2)^2 * P (q^2) (q^2) := by
  have h : phi q = ramanujanTheta q q := by
    unfold phi ramanujanTheta
    exact tsum_congr fun n => (phi_term q hq0 n).symm
  rw [h,ramanujanTheta_eq_thetaProduct q q hq0 hq0
    (by rw [← pow_two]; exact disk_sq hq),ramanujanThetaProduct,← pow_two q] <;> ring

private theorem phi_nat (q : ℂ) :
    PF.ramPhi q = phi q := by
  unfold PF.ramPhi phi
  apply tsum_congr
  intro n
  have he : ((n.natAbs^2 : ℕ) : ℤ)=n^2 := by
    cases n with
    | ofNat m => simp
    | negSucc m =>
      rw [show Int.negSucc m = -((m+1 : ℕ):ℤ) by omega]
      simp [neg_sq]
  rw [← zpow_natCast,he]

private def tri (x : ℂ) (n : ℤ) := x^(thetaForwardInteger n)

private theorem tri_term (x : ℂ) (n : ℤ) :
    ramanujanThetaTerm x 1 n = tri x n := by
  unfold ramanujanThetaTerm tri
  rw [one_pow,mul_one,← zpow_natCast,thetaForwardExponent_cast]

private theorem tri_sum (x : ℂ) (hx : ‖x‖ < 1) :
    Summable (tri x) := by
  have hs := thetaSummable_of_norm_mul_lt_one x 1 (by simpa using hx)
  exact hs.congr (tri_term x)

private theorem tri_nat (x : ℂ) (n : ℕ) :
    tri x (n : ℤ) = x^(n*(n+1)/2) := by
  rw [← tri_term x,ramanujanThetaTerm,one_pow,mul_one,thetaForwardExponent_natCast]

private theorem tri_negSucc (x : ℂ) (n : ℕ) :
    tri x (Int.negSucc n) = x^(n*(n+1)/2) := by
  rw [← tri_term x,ramanujanThetaTerm,one_pow,mul_one,
    show Int.negSucc n = -((n+1 : ℕ):ℤ) by omega,
    thetaForwardExponent_neg_natCast]
  congr 1
  simp [Nat.mul_comm]

private theorem tri_tsum (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℤ, tri x n) = 2*psi x := by
  have hs := (tri_sum x hx).comp_injective Int.ofNat_injective
  have ht : Summable (fun n : ℕ => x^(n*(n+1)/2)) :=
    hs.congr (tri_nat x)
  have he : tri x = Int.rec (motive := fun _ => ℂ)
      (fun n : ℕ => x^(n*(n+1)/2)) (fun n : ℕ => x^(n*(n+1)/2)) := by
    funext n
    cases n with
    | ofNat n => exact tri_nat x n
    | negSucc n => exact tri_negSucc x n
  rw [he,tsum_int_rec ht ht]
  unfold psi
  ring

private theorem psi_prod (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    psi x = P x x * P (-x) x^2 := by
  have h := tri_tsum x hx
  have htheta : (∑' n : ℤ, tri x n) = ramanujanTheta x 1 :=
    tsum_congr fun n => (tri_term x n).symm
  rw [htheta,ramanujanTheta_eq_thetaProduct x 1 hx0 one_ne_zero
    (by simpa using hx),ramanujanThetaProduct,mul_one] at h
  have hs := qPochhammerInfinity_one_step (-1) x hx
  norm_num at hs
  rw [hs] at h
  change P (-x) x * (2*P (-x) x) * P x x = 2*psi x at h
  linear_combination -h / 2

private theorem phi_dissection (q Q R : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hQe : q^2=Q) (hRe : Q^2=R) :
    phi q^2 = phi Q^2 + 4*q*psi R^2 := by
  have hQ : ‖Q‖ < 1 := hQe ▸ disk_sq hq
  have hR : ‖R‖ < 1 := hRe ▸ disk_sq hQ
  have hQ0 : Q ≠ 0 := hQe ▸ pow_ne_zero 2 hq0
  have hR0 : R ≠ 0 := hRe ▸ pow_ne_zero 2 hQ0
  have hQz (k : ℤ) : Q^k = q^((2:ℤ)*k) := by
    rw [zpow_mul]
    rw [show q^(2:ℤ)=Q by first | exact hQe | (have hsimpa_aux := hQe; simp only [zpow_natCast] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hQe; simp only [zpow_natCast] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta zpow_natCast; simpa only [zpow_natCast] using hQe) | simpa only [zpow_natCast] using hQe ]
  have hR4 : q^4=R := by rw [← hRe,← hQe]; ring
  have hRz (k : ℤ) : R^k = q^((4:ℤ)*k) := by
    rw [zpow_mul]
    rw [show q^(4:ℤ)=R by first | exact hR4 | (have hsimpa_aux := hR4; simp only [zpow_natCast] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hR4; simp only [zpow_natCast] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta zpow_natCast; simpa only [zpow_natCast] using hR4) | simpa only [zpow_natCast] using hR4 ]
  let e := RNotes.PartI.Chapter03.RRDegreeTwoLattice.parityEquiv
  let f : ℤ × ℤ → ℂ := fun p => q^(p.1^2)*q^(p.2^2)
  have hf := pairSummable (phi_sum q hq hq0) (phi_sum q hq hq0)
  have hcomp : Summable (fun p : Fin 2 × ℤ × ℤ => f (e p)) :=
    (e.summable_iff (f := f)).2 hf
  have h0 : (∑' p : ℤ × ℤ, f (e (0,p))) = phi Q^2 := by
    calc
      _ = ∑' p : ℤ × ℤ, Q^(p.1^2)*Q^(p.2^2) := by
        apply tsum_congr
        intro p
        rcases p with ⟨s,t⟩
        change q^((s+t+0)^2)*q^((s-t)^2)=Q^(s^2)*Q^(t^2)
        simp only [add_zero]
        rw [hQz (s^2), hQz (t^2), ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        ring
      _ = _ := by rw [pairTsum (phi_sum Q hQ hQ0) (phi_sum Q hQ hQ0),phi,pow_two]
  have h1 : (∑' p : ℤ × ℤ, f (e (1,p))) = 4*q*psi R^2 := by
    calc
      _ = ∑' p : ℤ × ℤ, q*(tri R p.1*tri R p.2) := by
        apply tsum_congr
        intro p
        rcases p with ⟨s,t⟩
        change q^((s+t+1)^2)*q^((s-t)^2)=q*(tri R s*tri R t)
        have hexp : (s+t+1)^2+(s-t)^2 =
            1+(4*thetaForwardInteger s+4*thetaForwardInteger t) := by
          nlinarith [two_mul_thetaForwardInteger s,two_mul_thetaForwardInteger t]
        calc
          _ = q^((s+t+1)^2+(s-t)^2) := (zpow_add₀ hq0 _ _).symm
          _ = q^(1+(4*thetaForwardInteger s+4*thetaForwardInteger t)) := by rw [hexp]
          _ = q*(tri R s*tri R t) := by
            rw [zpow_add₀ hq0, zpow_one, zpow_add₀ hq0, tri, tri, ← hRz, ← hRz]
      _ = _ := by
        rw [tsum_mul_left,pairTsum (tri_sum R hR) (tri_sum R hR),tri_tsum R hR]
        ring
  calc
    _ = ∑' p : ℤ × ℤ, f p := by
      rw [pairTsum (phi_sum q hq hq0) (phi_sum q hq hq0),phi,pow_two]
    _ = ∑' p : Fin 2 × ℤ × ℤ, f (e p) := (e.tsum_eq f).symm
    _ = ∑' i : Fin 2, ∑' p : ℤ × ℤ, f (e (i,p)) := hcomp.tsum_prod
    _ = _ := by rw [tsum_fintype,Fin.sum_univ_two,h0,h1]

private theorem sign_square (n : ℕ) :
    (-1 : ℂ)^n * (-1 : ℂ)^(n^2) = 1 := by
  rcases Nat.even_or_odd' n with ⟨k,hk|hk⟩
  · have hn : Even n := ⟨k,by omega⟩
    have hs : Even (n^2) := ⟨2*k^2,by rw [hk]; ring⟩
    simp [hn.neg_one_pow,hs.neg_one_pow]
  · have hn : Odd n := ⟨k,by omega⟩
    have hs : Odd (n^2) := ⟨2*k^2+2*k,by rw [hk]; ring⟩
    simp [hn.neg_one_pow,hs.neg_one_pow]

private def mu (Q R : ℂ) : ℂ :=
  ∑' n : ℕ, F (-Q) R n * Q^(n^2) / F (-R) R n^2

private theorem mu_alpha (Q R : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hRe : Q^2=R) :
    mu Q R + 4*alpha Q R = P (-Q) R*phi Q/P Q (-Q)^2 := by
  have hR : ‖R‖ < 1 := hRe ▸ disk_sq hQ
  have hnQ : ‖-Q‖ < 1 := by simpa using hQ
  have hnR : ‖-R‖ < 1 := by simpa using hR
  have horb : ∀ k : ℤ, (1:ℂ) ≠ -((-Q)^k) := by
    intro k hk
    have hz : 1+(-Q)^k=0 := by linear_combination hk
    exact RNotes.PartI.Chapter12.Entry_12_2_2.one_add_zpow_ne_zero
      (-Q) hnQ (neg_ne_zero.mpr hQ0) k hz
  have h := RNotes.PartI.Chapter12.Entry_12_3_2.entry_12_3_2 (-Q) 1
    ⟨hnQ,neg_ne_zero.mpr hQ0,one_ne_zero,horb⟩
  have hr : (-Q)^2=R := by rw [neg_sq,hRe]
  simp only [hr,neg_mul,one_mul,div_one,neg_neg,one_div,inv_one] at h
  have hA : (∑' n : ℕ, (-1:ℂ)^n * F (-Q) R n * (-Q)^(n^2) /
      (F (-1) R (n+1)*F (-R) R n)) = mu Q R/2 := by
    unfold mu
    rw [← tsum_div_const]
    apply tsum_congr
    intro n
    have hh : F (-1) R (n+1) = 2*F (-R) R n := by
      calc
        F (-1) R (n+1) = (1-(-1:ℂ))*F ((-1:ℂ)*R) R n :=
          finiteQPoch_succ_head (-1 : ℂ) R n
        _ = _ := by rw [neg_one_mul]; norm_num
    have hsign : (-1:ℂ)^n * (-Q)^(n^2) = Q^(n^2) := by
      rw [neg_pow Q, ← mul_assoc, sign_square, one_mul]
    rw [hh, show (-1:ℂ)^n * F (-Q) R n * (-Q)^(n^2) =
      F (-Q) R n * ((-1:ℂ)^n * (-Q)^(n^2)) by ring, hsign]
    have hd := F_ne (-R) R hnR hR n
    field_simp [hd] <;> ring
  have hB : (∑' n : ℕ, (-1:ℂ)^n * F (-Q) R n * (-Q)^((n+1)^2) /
      (F Q R (n+1)*F Q R (n+1))) = -alpha Q R := by
    have ha := RNotes.PartI.Chapter12.Entry_12_5_1.entry_12_5_1 Q
    unfold RNotes.PartI.Chapter12.entry_12_5_1 at ha
    specialize ha hQ
    rw [hRe] at ha
    change alpha Q R = (∑' n : ℕ, F (-Q) R n*Q^((n+1)^2)/F Q R (n+1)^2) at ha
    rw [ha,← tsum_neg]
    apply tsum_congr
    intro n
    have hs : (-1:ℂ)^n * (-1:ℂ)^((n+1)^2) = -1 := by
      have hs' := sign_square (n+1)
      rw [pow_succ (-1:ℂ) n] at hs'
      linear_combination -hs'
    have hsign : (-1:ℂ)^n * (-Q)^((n+1)^2) = -Q^((n+1)^2) := by
      rw [neg_pow Q, ← mul_assoc, hs]
      ring
    rw [show (-1:ℂ)^n * F (-Q) R n * (-Q)^((n+1)^2) =
      F (-Q) R n * ((-1:ℂ)^n * (-Q)^((n+1)^2)) by ring, hsign]
    rw [← pow_two (F Q R (n+1))]
    ring
  have hhead := qPochhammerInfinity_one_step (-1) (-Q) hnQ
  norm_num at hhead
  change P (-1) (-Q) = 2*P Q (-Q) at hhead
  have hd := P_ne Q (-Q) hQ hnQ
  rw [hA,hB,phi_nat] at h
  change mu Q R/2 - (1+1)*(-alpha Q R) =
    P (-Q) R*phi Q/(P (-1) (-Q)*P Q (-Q)) at h
  rw [hhead] at h
  calc
    _ = 2*(mu Q R/2-(1+1)*(-alpha Q R)) := by ring
    _ = _ := by rw [h]; field_simp [hd] <;> ring

private theorem finish (q Q R S : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hQe : q^2=Q) (hRe : Q^2=R) (hSe : R^2=S) :
    mu Q R + 4*lam q Q R = phi q^2/psi (-Q) := by
  have hQ : ‖Q‖ < 1 := hQe ▸ disk_sq hq
  have hR : ‖R‖ < 1 := hRe ▸ disk_sq hQ
  have hS : ‖S‖ < 1 := hSe ▸ disk_sq hR
  have hQ0 : Q ≠ 0 := hQe ▸ pow_ne_zero 2 hq0
  have hR0 : R ≠ 0 := hRe ▸ pow_ne_zero 2 hQ0
  have hnQ : ‖-Q‖ < 1 := by simpa using hQ
  have hnR : ‖-R‖ < 1 := by simpa using hR
  have h1 := P_pair Q R hR
  rw [hRe,hSe] at h1
  have h2 := P_pair R R hR
  rw [hSe] at h2
  have h3 := P_even R R hR
  rw [hSe,show R*R=S by rw [← hSe]; ring] at h3
  have h4 := P_even Q (-Q) hnQ
  rw [neg_sq,hRe,show Q*(-Q) = -R by rw [← hRe]; ring] at h4
  have h5 := P_even (-Q) (-Q) hnQ
  rw [neg_sq,hRe,show -Q*(-Q)=R by rw [← hRe]; ring] at h5
  have d1 := P_ne Q R hQ hR
  have d2 := P_ne (-Q) R hnQ hR
  have d3 := P_ne R R hR hR
  have d4 := P_ne (-R) R hnR hR
  have d5 := P_ne R S hR hS
  have d6 := P_ne S S hS hS
  have hunit : P Q R*P (-R) R*P (-Q) R=1 := by
    apply mul_left_cancel₀ d3
    calc
      _ = (P Q R*P (-Q) R)*(P R R*P (-R) R) := by ring
      _ = P R R := by rw [h1,h2,← h3]
      _ = _ := by ring
  have hunit' : P Q (-Q)*P (-Q) R=1 := by rw [h4]; exact hunit
  have hinv : P Q (-Q) = 1/P (-Q) R := (eq_div_iff d2).2 hunit'
  have hp : psi (-Q)=P R R/P (-Q) R := by
    rw [psi_prod (-Q) hnQ (neg_ne_zero.mpr hQ0),neg_neg,h5,hinv]
    field_simp [d2] <;> ring
  have hm := mu_alpha Q R hQ hQ0 hRe
  have hl := lambda_split q Q R S hq hQe hRe hSe
  have hmu : mu Q R + 4*alpha Q R = phi Q^2/psi (-Q) := by
    rw [hm,hp,hinv,phi_prod Q hQ hQ0,hRe]
    field_simp [d2,d3] <;> ring
  have hc : q*P S S*P (-R) R/(P R S*P Q R) = q*psi R^2/psi (-Q) := by
    have hden : P R S*P Q R = (P Q R)^2*P (-Q) R := by
      rw [← h1]; ring
    have hden' : P R S*P Q R*(P (-R) R)^2*P (-Q) R=1 := by
      rw [hden]
      calc
        _ = (P Q R*P (-R) R*P (-Q) R)^2 := by ring
        _ = 1 := by rw [hunit]; norm_num
    have hdeninv : P R S*P Q R = 1/((P (-R) R)^2*P (-Q) R) := by
      apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 d4) d2)).2
      calc
        _ = P R S*P Q R*(P (-R) R)^2*P (-Q) R := by ring
        _ = 1 := hden'
    rw [hp,psi_prod R hR hR0,← h2,hdeninv]
    field_simp [d2,d3,d4] <;> ring
  rw [hl,hc,mul_add,← add_assoc,hmu,phi_dissection q Q R hq hq0 hQe hRe]
  simp only [div_eq_mul_inv]
  ring

/-- Entry 12.5.2: `entry_12_5_2` holds for all parameters. -/
theorem entry_12_5_2 (q : ℂ) : RNotes.PartI.Chapter12.entry_12_5_2 q := by
  unfold RNotes.PartI.Chapter12.entry_12_5_2
  intro hq
  change ‖q‖ < 1 at hq
  by_cases h0 : q=0
  · subst q
    have hm : (∑' n : ℕ, F (-(0:ℂ)^2) (0^4) n *
        (0:ℂ)^(2*n^2)/F (-(0^4)) (0^4) n^2)=1 := by
      rw [tsum_eq_single 0]
      · norm_num [F,Upstream.finiteQPoch_zero]
      · intro n hn
        rw [zero_pow (by positivity : 2*n^2 ≠ 0),mul_zero,zero_div]
    have hl : (∑' n : ℕ, F (-(0:ℂ)) 0 (2*n) *
        (0:ℂ)^(n+1)/F (-(0^2)) (0^4) (n+1))=0 := by
      simp
    have hp : phi (0:ℂ)=1 := by
      unfold phi
      rw [tsum_eq_single 0]
      · norm_num
      · intro n hn
        exact zero_zpow _ (pow_ne_zero 2 hn)
    have hs : psi (0:ℂ)=1 := by
      unfold psi
      rw [tsum_eq_single 0]
      · norm_num
      · intro n hn
        have he : n*(n+1)/2 ≠ 0 := by
          have hh : 1 ≤ n := by omega
          have hh' : 2 ≤ n*(n+1) := by nlinarith
          omega
        exact zero_pow he
    rw [hm,hl,hp]
    norm_num [hs]
  · have he : q^4=(q^2)^2 := by ring
    have h := finish q (q^2) (q^4) ((q^4)^2) hq h0 rfl he.symm rfl
    unfold mu lam at h
    have hh : (fun n : ℕ => F (-(q^2)) (q^4) n *
        (q^2)^(n^2)/F (-(q^4)) (q^4) n^2) =
        fun n : ℕ => F (-(q^2)) (q^4) n *
          q^(2*n^2)/F (-(q^4)) (q^4) n^2 := by
      funext n
      rw [pow_mul]
    rw [hh] at h
    exact h

end

end RNotes.PartI.Chapter12.Entry_12_5_2


