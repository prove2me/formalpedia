-- Prove2me | Definitions.hex_d8.hex_23.Def_RNotes_PartI_Chapter03_CharacterLambertFive
-- name    : RNotes_PartI_Chapter03_CharacterLambertFive
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:40:08.16682+00:00
-- url     : https://prove2.me/theorems/d823e0fc-ed3f-56cd-a9e0-3edf8f66e7e2
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.CharacterLambertFive
-- statement:
--   Support module `RNotes.PartI.Chapter03.CharacterLambertFive` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.CharacterLambertFive of the rnote repository at 10f18208.

import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Definitions.hex_ae.hex_96.Def_RNotesQseries_Pending_Chapter15_R_ODE
import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Character Lambert identity for Entry 3.2.4

This file proves the character identity needed for Entry 3.2.4:
    5q[L₁+L₄-L₂-L₃] = 1 - f(-q)⁵/f(-q⁵)

The proof uses the formal power series identity chan_theorem_11_7 from
RNotesQseries.Pending.Ch15RODE, which states:
    chan15LHSPS * expand 5 qPochInfPS = qPochInfPS⁵

By evaluating at q in the unit disk, we obtain the analytic identity.
-/

namespace RNotes.PartI.Chapter03.CharacterLambertFive

open Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter03
open RNotes.PartI.Chapter02.ProductDerivative
open RNotesQseries.Pending.Ch15RODE
open RNotesQseries.PartIV.Ch19

noncomputable section

private def chi (m : ℕ) : ℂ := (legendre5 m : ℂ)

private lemma chi_norm_le (m : ℕ) : ‖chi m‖ ≤ 1 := by
  have hm : m % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h : m % 5 <;> norm_num [chi, legendre5, h]

private lemma chi_period (a n : ℕ) : chi (a+5*n) = chi a := by
  have h : (a+5*n)%5 = a%5 := by omega
  simp only [chi, legendre5, h]

private def sigmaChi (N : ℕ) : ℂ :=
  ∑ d ∈ N.divisors, (d:ℂ)*chi d

private lemma sigmaChi_zero : sigmaChi 0 = 0 := by
  simp [sigmaChi]

private def term (q : ℂ) (d : ℕ) : ℂ :=
  chi d * (d:ℂ) * q^d / (1-q^d)

private def pairTerm (q : ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  chi (p.1:ℕ) * ((p.1:ℕ):ℂ) * q^((p.1:ℕ)*(p.2:ℕ))

private lemma pair_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (pairTerm q) := by
  have hb : Summable (fun p : ℕ+ × ℕ+ =>
      ((p.1:ℕ):ℂ) * q^((p.1:ℕ)*(p.2:ℕ))) := by
    simpa [pow_one, mul_comm] using
      (summable_prod_mul_pow (𝕜 := ℂ) 1 hq).prod_symm
  apply hb.norm.of_norm_bounded
  intro p
  calc
    ‖pairTerm q p‖ =
      ‖chi (p.1:ℕ)‖ * ‖((p.1:ℕ):ℂ)*q^((p.1:ℕ)*(p.2:ℕ))‖ := by
        rw [pairTerm,mul_assoc,norm_mul]
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (chi_norm_le (p.1:ℕ))
          (norm_nonneg (((p.1:ℕ):ℂ)*q^((p.1:ℕ)*(p.2:ℕ))))

private lemma pair_row (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ+) :
    (∑' j : ℕ+, pairTerm q (d,j)) = term q (d:ℕ) := by
  have hr : ‖q^(d:ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt d.2)
  change (∑' j : ℕ+, chi (d:ℕ)*((d:ℕ):ℂ)*
      q^((d:ℕ)*(j:ℕ))) = term q (d:ℕ)
  rw [tsum_pnat_eq_tsum_succ (f := fun j : ℕ =>
    chi (d:ℕ)*((d:ℕ):ℂ)*q^((d:ℕ)*j))]
  calc
    _ = ∑' j : ℕ, (chi (d:ℕ)*((d:ℕ):ℂ)*q^(d:ℕ)) *
                    (q^(d:ℕ))^j := by
      apply tsum_congr
      intro j
      rw [pow_mul,pow_succ']
      ring
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hr]
      unfold term
      ring

private lemma pair_fiber (q : ℂ) (N : ℕ+) :
    (∑' p : Nat.divisorsAntidiagonal (N:ℕ),
      pairTerm q (sigmaAntidiagonalEquivProd ⟨N,p⟩)) =
      sigmaChi (N:ℕ)*q^(N:ℕ) := by
  classical
  simp only [tsum_fintype, Finset.univ_eq_attach]
  change (∑ p ∈ (N:ℕ).divisorsAntidiagonal.attach,
      chi p.1.1 * (p.1.1:ℂ) * q^(p.1.1*p.1.2)) =
      sigmaChi (N:ℕ)*q^(N:ℕ)
  rw [Finset.sum_attach (N:ℕ).divisorsAntidiagonal
      (fun p : ℕ × ℕ => chi p.1 * (p.1:ℂ)*q^(p.1*p.2))]
  calc
    _ = ∑ p ∈ (N:ℕ).divisorsAntidiagonal,
          (chi p.1 * (p.1:ℂ))*q^(N:ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = sigmaChi (N:ℕ)*q^(N:ℕ) := by
      rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal
        (fun a _ => chi a*(a:ℂ))]
      unfold sigmaChi
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      ring

private def M (q : ℂ) : ℂ := ∑' n : ℕ, term q (n+1)

private lemma term_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => term q (n+1)) := by
  have hp : Summable (fun d : ℕ+ => term q (d:ℕ)) :=
    (pair_summable q hq).prod.congr (pair_row q hq)
  exact summable_pnat_iff_summable_succ.mp hp

private theorem hasSum_sigmaChi (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ => sigmaChi N*q^N) (M q) := by
  classical
  have hk := pair_summable q hq
  have hs : Summable
      (fun p : Σ N : ℕ+, Nat.divisorsAntidiagonal (N:ℕ) =>
        pairTerm q (sigmaAntidiagonalEquivProd p)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hk
  have hp : Summable (fun N : ℕ+ => sigmaChi (N:ℕ)*q^(N:ℕ)) :=
    hs.sigma.congr (pair_fiber q)
  have hn : Summable (fun N : ℕ => sigmaChi N*q^N) :=
    summable_pnat_iff_summable_nat.mp hp
  have hzero : sigmaChi 0*q^0 = 0 := by simp [sigmaChi_zero]
  have hpnat :
      (∑' N : ℕ+, sigmaChi (N:ℕ)*q^(N:ℕ)) =
      ∑' N : ℕ, sigmaChi N*q^N := by
    simpa only [hzero,zero_add] using tsum_zero_pnat_eq_tsum_nat hn
  have heq : M q = ∑' N : ℕ, sigmaChi N*q^N := by
    calc
      M q = ∑' d : ℕ+, term q (d:ℕ) := by
        unfold M
        rw [tsum_pnat_eq_tsum_succ]
      _ = ∑' p : ℕ+ × ℕ+, pairTerm q p := by
        rw [hk.tsum_prod]
        exact tsum_congr (fun d => (pair_row q hq d).symm)
      _ = ∑' p : Σ N : ℕ+, Nat.divisorsAntidiagonal (N:ℕ),
              pairTerm q (sigmaAntidiagonalEquivProd p) :=
        (sigmaAntidiagonalEquivProd.tsum_eq (pairTerm q)).symm
      _ = ∑' N : ℕ+, sigmaChi (N:ℕ)*q^(N:ℕ) := by
        rw [hs.tsum_sigma]
        exact tsum_congr (pair_fiber q)
      _ = _ := hpnat
  rw [heq]
  exact hn.hasSum

private def modFiveEquiv : (Fin 5 × ℕ) ≃ ℕ where
  toFun p := p.1.val + 5*p.2
  invFun n := (⟨n%5,Nat.mod_lt _ (by decide)⟩,n/5)
  left_inv := by
    rintro ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (i.val+5*n)%5 = i.val
      omega
    · change (i.val+5*n)/5 = n
      omega
  right_inv := by
    intro n
    change n%5+5*(n/5) = n
    omega

private lemma tsum_modFive (f : ℕ → ℂ) (hf : Summable f) :
    (∑' n : ℕ, f n) =
      ∑ i : Fin 5, ∑' j : ℕ, f (i.val+5*j) := by
  have hs : Summable (fun p : Fin 5 × ℕ => f (p.1.val+5*p.2)) :=
    modFiveEquiv.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin 5 × ℕ, f (p.1.val+5*p.2) :=
      (modFiveEquiv.tsum_eq f).symm
    _ = _ := by rw [hs.tsum_prod,tsum_fintype]

private lemma term_ap (q : ℂ) (a n : ℕ) :
    term q (a+5*n) = chi a * weightedLambertTerm a 5 q n := by
  unfold term weightedLambertTerm
  rw [chi_period]
  ring

private lemma M_eq_moving (q : ℂ) (hq : ‖q‖ < 1) :
    M q = q*(movingLambertSum 1 5 q + movingLambertSum 4 5 q -
               movingLambertSum 2 5 q - movingLambertSum 3 5 q) := by
  have hrow (i : Fin 5) :
      (∑' j : ℕ, term q (i.val+5*j+1)) =
        chi (i.val+1) *
          (∑' j : ℕ, weightedLambertTerm (i.val+1) 5 q j) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [show i.val+5*j+1 = (i.val+1)+5*j by omega,term_ap]
  unfold M
  rw [tsum_modFive _ (term_summable q hq)]
  simp_rw [hrow]
  norm_num [Fin.sum_univ_succ,chi]
  rw [← mul_movingLambertSum 1 5 (by decide) q,
      ← mul_movingLambertSum 2 5 (by decide) q,
      ← mul_movingLambertSum 3 5 (by decide) q,
      ← mul_movingLambertSum 4 5 (by decide) q]
  ring

private def evalTerm (q : ℂ) (A : PowerSeries ℂ) (n : ℕ) : ℂ :=
  A.coeff n*q^n

private def Eval (q : ℂ) (A : PowerSeries ℂ) (v : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖evalTerm q A n‖) ∧
    HasSum (evalTerm q A) v

private lemma evalTerm_mul (q : ℂ) (A B : PowerSeries ℂ) (n : ℕ) :
    evalTerm q (A*B) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        evalTerm q A ij.1 * evalTerm q B ij.2 := by
  unfold evalTerm
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← he,pow_add]
  ring

private lemma eval_mul {q : ℂ} {A B : PowerSeries ℂ} {u v : ℂ}
    (hA : Eval q A u) (hB : Eval q B v) : Eval q (A*B) (u*v) := by
  have hn : Summable (fun n : ℕ => ‖evalTerm q (A*B) n‖) := by
    apply (summable_norm_sum_mul_antidiagonal_of_summable_norm
      hA.1 hB.1).congr
    intro n
    rw [evalTerm_mul]
  refine ⟨hn,?_⟩
  have he : (∑' n : ℕ, evalTerm q (A*B) n) = u*v := by
    calc
      _ = ∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            evalTerm q A ij.1 * evalTerm q B ij.2 :=
        tsum_congr (evalTerm_mul q A B)
      _ = (∑' n : ℕ, evalTerm q A n) *
            (∑' n : ℕ, evalTerm q B n) :=
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          hA.1 hB.1).symm
      _ = u*v := by rw [hA.2.tsum_eq,hB.2.tsum_eq]
  rw [← he]
  exact hn.of_norm.hasSum

private lemma eval_one (q : ℂ) : Eval q 1 1 := by
  have he : evalTerm q (1 : PowerSeries ℂ) =
      fun n => if n=0 then 1 else 0 := by
    funext n
    by_cases hn : n=0 <;> simp [evalTerm,PowerSeries.coeff_one,hn]
  have h : HasSum (evalTerm q (1 : PowerSeries ℂ)) 1 := by
    rw [he]
    exact hasSum_ite_eq 0 _
  exact ⟨h.summable.norm,h⟩

private lemma eval_pow {q : ℂ} {A : PowerSeries ℂ} {v : ℂ}
    (hA : Eval q A v) (k : ℕ) : Eval q (A^k) (v^k) := by
  induction k with
  | zero => simpa only [pow_zero] using eval_one q
  | succ k ih => simpa only [pow_succ] using eval_mul ih hA

private lemma norm_eulerCoeff_le (n : ℕ) :
    ‖(qPochInfPS ℂ).coeff n‖ ≤ 1 := by
  rw [coeff_qPochInfPS_eq_pentagonalSign]
  exact norm_pentagonalSign_cast_le n

private lemma eval_euler (q : ℂ) (hq : ‖q‖ < 1) :
    Eval q (qPochInfPS ℂ) (fm q) := by
  have hn : Summable (fun n : ℕ => ‖evalTerm q (qPochInfPS ℂ) n‖) := by
    simpa only [evalTerm,coeff_qPochInfPS_eq_pentagonalSign] using
      summable_norm_pentagonalSign_mul_pow q hq
  refine ⟨hn,?_⟩
  have he :
      fm q = ∑' n : ℕ, evalTerm q (qPochInfPS ℂ) n := by
    change RNotes.qPochhammerInfinity q q =
      ∑' n : ℕ, (qPochInfPS ℂ).coeff n * q^n
    exact (RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer q).symm.trans
      (eulerPentagonalInfiniteProduct_eq_tsum_qPochInfPS_coeff q hq)
  rw [he]
  exact hn.of_norm.hasSum

private abbrev Q5 : PowerSeries ℂ :=
  PowerSeries.expand 5 (by decide) (qPochInfPS ℂ)

private lemma eval_euler_expand_five (q : ℂ) (hq : ‖q‖ < 1) :
    Eval q Q5 (fm (q^5)) := by
  classical
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hE := eval_euler (q^5) hq5
  have hn : Summable (fun n : ℕ => ‖evalTerm q Q5 n‖) := by
    refine Summable.of_nonneg_of_le
      (f := fun n : ℕ => ‖q‖^n)
      (g := fun n : ℕ => ‖evalTerm q Q5 n‖)
      (fun n => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    intro n
    change ‖Q5.coeff n * q^n‖ ≤ ‖q‖^n
    rw [norm_mul,norm_pow]
    have hc : ‖Q5.coeff n‖ ≤ 1 := by
      change ‖(PowerSeries.expand 5 (by decide)
        (qPochInfPS ℂ)).coeff n‖ ≤ 1
      rw [PowerSeries.coeff_expand]
      split_ifs
      · exact norm_eulerCoeff_le _
      · simp
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg q) n)
  refine ⟨hn,?_⟩
  have hinj : Function.Injective (fun m : ℕ => 5*m) := by
    intro a b h
    change 5*a = 5*b at h
    omega
  have hsupp : Function.support (evalTerm q Q5) ⊆
      Set.range (fun m : ℕ => 5*m) := by
    intro n hn'
    by_contra hnot
    have hnd : ¬ 5 ∣ n := by
      rintro ⟨m,hm⟩
      exact hnot ⟨m,hm.symm⟩
    change evalTerm q Q5 n ≠ 0 at hn'
    apply hn'
    simp [evalTerm,Q5,PowerSeries.coeff_expand,hnd]
  have hsum : (∑' n : ℕ, evalTerm q Q5 n) = fm (q^5) := by
    calc
      _ = ∑' m : ℕ, evalTerm q Q5 (5*m) :=
        (hinj.tsum_eq hsupp).symm
      _ = ∑' m : ℕ, evalTerm (q^5) (qPochInfPS ℂ) m := by
        apply tsum_congr
        intro m
        simp only [evalTerm,Q5,PowerSeries.coeff_expand_mul,pow_mul]
      _ = _ := hE.2.tsum_eq
  rw [← hsum]
  exact hn.of_norm.hasSum

private lemma evalTerm_chan (q : ℂ) (n : ℕ) :
    evalTerm q (chan15LHSPS ℂ) n =
      (if n=0 then 1 else 0) - 5*(sigmaChi n*q^n) := by
  by_cases hn : n=0
  · subst n
    simp [evalTerm,chan15LHSCoeff,chan15LHSCoeffInt,sigmaChi_zero]
  · simp only [evalTerm,coeff_chan15LHSPS,chan15LHSCoeff,
      chan15LHSCoeffInt,if_neg hn,sigmaChi,chi]
    push_cast
    ring

private lemma eval_chan (q : ℂ) (hq : ‖q‖ < 1) :
    Eval q (chan15LHSPS ℂ) (1-5*M q) := by
  have hs := hasSum_sigmaChi q hq
  have h1 : HasSum (fun n : ℕ => if n=0 then (1:ℂ) else 0) 1 :=
    hasSum_ite_eq 0 _
  have h := h1.sub (hs.mul_left (5:ℂ))
  have he : HasSum (evalTerm q (chan15LHSPS ℂ)) (1-5*M q) := by
    convert h using 1 <;> (try rfl)
    funext n
    exact evalTerm_chan q n
  exact ⟨he.summable.norm,he⟩

/-- The weighted character Lambert identity, in denominator-cleared form.
This exports the actual weighted series, rather than the four unweighted
logarithmic-derivative sums. -/
theorem character_lambert_five_weighted (q : ℂ) (hq : ‖q‖ < 1) :
    (1 - 5 * (∑' n : ℕ,
      (((legendre5 (n + 1) : ℤ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        q ^ (n + 1) / (1 - q ^ (n + 1))))) * fm (q ^ 5) = fm q ^ 5 := by
  change (1 - 5 * M q) * fm (q ^ 5) = fm q ^ 5
  have hp := eval_mul (eval_chan q hq) (eval_euler_expand_five q hq)
  have hf := eval_pow (eval_euler q hq) 5
  have he : chan15LHSPS ℂ * Q5 = (qPochInfPS ℂ) ^ 5 :=
    chan_theorem_11_7 ℂ
  rw [he] at hp
  exact hp.2.unique hf.2

theorem character_lambert_five_core (q : ℂ) (hq : ‖q‖ < 1) :
    5*q*(movingLambertSum 1 5 q + movingLambertSum 4 5 q -
         movingLambertSum 2 5 q - movingLambertSum 3 5 q) =
      1 - fm q^5/fm (q^5) := by
  have hp := eval_mul (eval_chan q hq) (eval_euler_expand_five q hq)
  have hf := eval_pow (eval_euler q hq) 5
  have he : chan15LHSPS ℂ * Q5 = (qPochInfPS ℂ)^5 :=
    chan_theorem_11_7 ℂ
  rw [he] at hp
  have hc : (1-5*M q)*fm (q^5) = fm q^5 :=
    hp.2.unique hf.2
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hn : fm (q^5) ≠ 0 := by
    simpa only [movingProduct,pow_one] using
      (movingProduct_ne_zero 1 1 (by decide) (by decide) hq5)
  have hd := (eq_div_iff hn).2 hc
  rw [M_eq_moving q hq] at hd
  linear_combination -hd

end

/-- The character identity: 5q[L₁+L₄-L₂-L₃] = 1 - f(-q)⁵/f(-q⁵). -/
theorem character_lambert_five (q : ℂ) (hq : ‖q‖ < 1) :
    5*q*(movingLambertSum 1 5 q + movingLambertSum 4 5 q -
         movingLambertSum 2 5 q - movingLambertSum 3 5 q) =
      1 - fm q^5/fm (q^5) := by
  exact RNotes.PartI.Chapter03.CharacterLambertFive.character_lambert_five_core q hq


