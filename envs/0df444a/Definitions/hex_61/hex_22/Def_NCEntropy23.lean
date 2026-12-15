-- Prove2me | Definitions.hex_61.hex_22.Def_NCEntropy23
-- name    : NCEntropy23
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:56:26.817741+00:00
-- url     : https://prove2.me/theorems/61228b20-4e28-5c18-8901-45103b574133
-- title:
--   Bell entropy before deletion and the comparison graph
-- statement:
--   Summing the residual entropies of matched Bell pairs gives the preliminary mean entropy before any records are deleted. Each mutual nomination then contributes an arrow between matched vertices. Connected components are paths or cycles, and a shift invisible to the differences is constant on each component. Four consecutive arrows witness a long component.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.BellPreliminary, Noncomputability.CopyReportBits, Noncomputability.BellStart, Noncomputability.ResidualCost.

import Definitions.hex_dd.hex_bf.Def_NCEntropy22
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic

/- Noncomputability.BellPreliminary -/
section
/-! # Mean Bell entropy before deletion, equation (4) -/

namespace Noncomputability.Sampling.Pivot
open Finset

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- Each block contributes its own width times its retention probability.
The joint law of retained blocks need not factor. -/
private theorem retained_mean (d : I → ℕ) (q : Ω → ℝ) (V : Ω → Finset I)
    (retain : ∀ j, (∑ ω, if j ∈ V ω then q ω else 0) = 4/5) :
    (∑ ω, q ω * Mask.width d (V ω)) = 4/5 * ((∑ j, d j : ℕ) : ℝ) := by
  have split (ω) : q ω * Mask.width d (V ω) =
      ∑ j, (if j ∈ V ω then q ω else 0) * (d j : ℝ) := by
    simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, Mask.width,
      Nat.cast_sum, mul_sum]
  simp_rw [split]
  rw [sum_comm, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, retain]

/-- The activation type and the switch at its partner enter only through
the two report probabilities and their intersections with no switch. -/
theorem bell_preliminary {b N : ℕ} (even : 2 ∣ b) (d : I → ℕ) (q : Ω → ℝ)
    (one : ∑ ω, q ω = 1) (a u p : ℝ) (V : Ω → Fin N → Finset I)
    (r : Ω → Fin N → Option Bool) (S : Ω → Finset (Fin N)) (σ : Equiv.Perm (Fin N))
    (retain : ∀ i j, (∑ ω, if j ∈ V ω i then q ω else 0) = 4/5)
    (report : ∀ i t, (∑ ω, if r ω i = some t then q ω else 0) = if t then a else u)
    (joint : ∀ i t, (∑ ω, if r ω i = some t ∧ σ i ∉ S ω then q ω else 0) =
      (1-p)*(if t then a else u)) :
    (∑ ω, q ω * ∑ i, preliminaryPair d b (V ω i) (r ω i) (decide (σ i ∈ S ω))) =
      (2-4/5-a-u)*N*((∑ j, d j : ℕ) : ℝ) + (1-p)*(a+u/2)*N*b := by
  let D := ((∑ j, d j : ℕ) : ℝ)
  have half : ((b/2 : ℕ) : ℝ) = (b:ℝ)/2 := by
    have h : (b/2 : ℕ) * 2 = b := Nat.div_mul_cancel even
    exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr (by exact_mod_cast h)
  have split (i : Fin N) (ω : Ω) :
      q ω * preliminaryPair d b (V ω i) (r ω i) (decide (σ i ∈ S ω)) =
        q ω * (2*D) - q ω * Mask.width d (V ω i) -
        ((if r ω i = some true then q ω else 0) +
         (if r ω i = some false then q ω else 0)) * D +
        ((if r ω i = some true ∧ σ i ∉ S ω then q ω else 0) * b +
         (if r ω i = some false ∧ σ i ∉ S ω then q ω else 0) * ((b:ℝ)/2)) := by
    rcases hr : r ω i with _ | (_ | _) <;> by_cases hs : σ i ∈ S ω <;>
      simp [preliminaryPair, D, hs, half] <;> ring
  have pair (i : Fin N) :
      (∑ ω, q ω * preliminaryPair d b (V ω i) (r ω i) (decide (σ i ∈ S ω))) =
        (2-4/5-a-u)*D + (1-p)*(a+u/2)*b := by
    have kept := retained_mean d q (fun ω => V ω i) (retain i)
    simp only [split, sum_add_distrib, sum_sub_distrib, ← sum_mul, one, kept, report, joint]
    simp only [D, Bool.false_eq_true, if_false, if_true]
    ring
  simp only [mul_sum]
  rw [sum_comm]
  simp only [pair, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, D]
  ring

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CopyReportBits -/
section
/-! # Entropy of simultaneous reports on paired uniform symbols -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private def reportKernel {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) :
    {x : Rows b n // copyReports σ a c h x = 0} ≃
      (∀ i, Invisible (a i) (c (σ i)) (h.1 i) (h.2 (σ i))) where
  toFun x i := by
    have read := (copy_reports_zero σ a c h x.val).mp x.property
    exact ⟨x.val i,read.1 i,by simpa only [Equiv.symm_apply_apply] using read.2 (σ i)⟩
  invFun y := ⟨fun i => (y i).val, by
    apply (copy_reports_zero σ a c h _).mpr
    refine ⟨fun i => (y i).property.1,fun j => ?_⟩
    simpa only [Equiv.apply_symm_apply] using (y (σ.symm j)).property.2⟩
  left_inv x := Subtype.ext rfl
  right_inv y := funext fun _ => Subtype.ext rfl

private theorem reportKernel_bits {b n : ℕ} (even : 2 ∣ b) (σ : Equiv.Perm (Fin n))
    (a c : Widths n) (binary : ∀ j, c j ≠ some false) (h : Tables b n) :
    QIT.log2 (Fintype.card {x : Rows b n // copyReports σ a c h x = 0}) =
      ∑ i, (b:ℝ)*(1 - fraction (c (σ i)))*(1 - fraction (a i)) := by
  let V := fun i => Invisible (a i) (c (σ i)) (h.1 i) (h.2 (σ i))
  have nz : ∀ i ∈ univ, (Fintype.card (V i) : ℝ) ≠ 0 := by
    intro i _
    letI : Nonempty (V i) := ⟨⟨0,map_zero _,map_zero _⟩⟩
    positivity
  rw [Fintype.card_congr (reportKernel σ a c h), Fintype.card_pi, Nat.cast_prod,
    QIT.log2, Real.log_prod nz, sum_div]
  exact sum_congr rfl fun i _ => invisible_count even _ _ (binary (σ i)) _ _

/-- Each matched pair contributes precisely its joint visible width. -/
theorem copy_report_bits {b n : ℕ} (even : 2 ∣ b) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (binary : ∀ j, c j ≠ some false) (h : Tables b n) :
    copyBits (copyReports σ a c h) =
      (b:ℝ) * ∑ i, Repair.jointWidth (fraction (a i)) (fraction (c (σ i))) := by
  have dim : QIT.log2 (Fintype.card (Rows b n)) = ∑ _ : Fin n, (b:ℝ) := by
    have card : (Fintype.card (Rows b n) : ℝ) = (2:ℝ)^(b*n) := by
      simp [Rows, Word, ZMod.card, pow_mul]
    rw [QIT.log2, card, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
      Nat.cast_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  let F := AddMonoidHom.mk' (copyReports σ a c h) (copy_reports_add σ a c h)
  have formula : copyBits (copyReports σ a c h) =
      QIT.log2 (Fintype.card (Rows b n)) -
      QIT.log2 (Fintype.card {x : Rows b n // copyReports σ a c h x = 0}) :=
    uniform_hom_bits F
  rw [formula, dim, reportKernel_bits even σ a c binary h, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold Repair.jointWidth
  ring

/-- Masking out any prescribed sets of first and second records costs the
sum of the changes of joint width, including pairs hit on both sides. -/
theorem copy_delete_bits {b n : ℕ} (even : 2 ∣ b) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (binary : ∀ j, c j ≠ some false) (h : Tables b n) (I J : Masks n) :
    copyBits (copyReports σ a c h) - copyBits (copyReports σ (post a I) (post c J) h) =
      (b:ℝ) * ∑ i, (Repair.jointWidth (fraction (a i)) (fraction (c (σ i))) -
        Repair.jointWidth (fraction (post a I i)) (fraction (post c J (σ i)))) := by
  have bin (j) : post c J j ≠ some false := by
    by_cases hj : j ∈ J <;> simp [post,hj,binary j]
  rw [copy_report_bits even σ a c binary h, copy_report_bits even σ _ _ bin h,
    sum_sub_distrib, mul_sub]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellStart -/
section
/-! # Cancellation of the initial copy width in the preliminary Bell entropy -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace BeforeFlags
variable {Ω : Type} [Fintype Ω] {n : ℕ} {q : Ω → ℝ} {σ : Equiv.Perm (Fin n)}
    {p : ℝ} (d : BeforeFlags q σ p)

/-- A switched second port reveals a whole word. At an ordinary
partner the first mask, raw report and hash are disjoint alternatives. -/
theorem pair_width (i : Fin n) :
    (∑ ω, q ω * Repair.jointWidth (fraction (d.first ω i))
      (fraction (initialSecond (d.S ω) (σ i)))) =
      Repair.jointWidth (4/5 + rawRate p + rawRate p/2) p := by
  letI := d.di
  have split (ω) :
      q ω * Repair.jointWidth (fraction (d.first ω i)) (fraction (initialSecond (d.S ω) (σ i))) =
        (if σ i ∈ d.S ω then q ω else 0) +
        (if d.j ∈ d.V ω i ∧ σ i ∉ d.S ω then q ω else 0) +
        (if d.r ω i = some true ∧ σ i ∉ d.S ω then q ω else 0) +
        (if d.r ω i = some false ∧ σ i ∉ d.S ω then q ω else 0) / 2 := by
    by_cases sw : σ i ∈ d.S ω
    · simp [Repair.jointWidth,initialSecond,sw,fraction]
    by_cases hv : d.j ∈ d.V ω i
    · simp [Repair.jointWidth,first,initialFirst,initialSecond,sw,hv,d.blank ω i hv,fraction]
    rcases hr : d.r ω i with _|(_|_) <;>
      simp [Repair.jointWidth,first,initialFirst,initialSecond,sw,hv,hr,fraction]
    ring
  simp_rw [split]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_div,d.switched,d.unpaired,
    d.joint,d.joint,Repair.jointWidth]
  ring

/-- No independence between different pairs or between tables and
public flags is used when evaluating this expectation. -/
theorem initial_reports {b : ℕ} (even : 2 ∣ b) (h : Ω → Tables b n) :
    (∑ ω, q ω * copyBits (copyReports σ (d.first ω) (initialSecond (d.S ω)) (h ω))) =
      b * ((n:ℝ) * Repair.jointWidth (4/5 + rawRate p + rawRate p/2) p) := by
  have bin (ω) (i) : initialSecond (d.S ω) i ≠ some false := by
    unfold initialSecond
    split <;> simp
  simp_rw [fun ω => copy_report_bits even σ (d.first ω) _ (bin ω) (h ω)]
  simp only [show ∀ x y : ℝ, x * (b*y) = b*(x*y) from fun _ _ => mul_left_comm _ _ _,
    ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [d.pair_width]
  simp [nsmul_eq_mul]

/-- The preliminary average is B₀, including the activation correction. -/
theorem initial_mean {b : ℕ} (even : 2 ∣ b) :
    (∑ ω, q ω * d.base b ω) = d.full b := by
  letI := d.fi
  letI := d.di
  exact bell_preliminary even d.d q d.one (rawRate p) (rawRate p) p d.V d.r d.S σ
    d.retain (fun i t => by simpa using d.report i t)
    (fun i t => by simpa using d.joint i t)

/-- The mean residual term used in the Bell block comes from a
per-flag decomposition and the numerical definition of the baseline. -/
theorem preliminary {b m k : ℕ} (even : 2 ∣ b) (e : Repair.Port m (Fin k) ≃ Fin n)
    (h : Ω → Tables b n) (rest : Ω → ℝ)
    (atFlag : ∀ ω, rest ω +
      copyBits (copyReports σ (d.first ω) (initialSecond (d.S ω)) (h ω)) = d.base b ω)
    (u : ℝ) (value : bits q + d.full b = (m+1:ℝ) * u) :
    bits q + (∑ ω, q ω * rest ω) = (m+1:ℝ) * (u - b * initialWidth k p) := by
  have len : n = (m+1)*k := by
    simpa [Repair.Port,PermutationTest.Site,Fintype.card_prod] using (Fintype.card_congr e).symm
  have eq := d.initial_mean even
  simp_rw [← atFlag,mul_add,sum_add_distrib] at eq
  rw [d.initial_reports even h] at eq
  have size : (n:ℝ) = (m+1:ℝ)*k := by exact_mod_cast len
  unfold initialWidth
  rw [size] at eq
  linarith only [eq,value]

end BeforeFlags

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ResidualCost -/
section
/-! # Assembling the preliminary Bell entropy from the separate pairs -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Positive contributions in extra account for untouched spectators.
The entropy of any independent auxiliary copy is subtracted there. -/
theorem BellBranch.from_pairs {m k b n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {f : Rows b n → Y} {s : Finset (Slot m k)} {t : ℝ} (d : BellBranch f s t)
    (even : 2 ∣ b) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (binary : ∀ j, c j ≠ some false) (h : Tables b n)
    {B : Type} [Fintype B] [DecidableEq B] (e : d.B ≃ (Fin n → B))
    (R : Fin n → Word b → QIT.State B) (extra cost : Fin n → ℝ) :
    letI := d.fa
    letI := d.fb
    letI := d.fc
    letI := d.db
    (∀ x i j, ((d.R x).reindex e).matrix i j = ∏ l, (R l (x l)).matrix (i l) (j l)) →
    QIT.log2 (Fintype.card d.C) - QIT.log2 (Fintype.card d.A) = ∑ i, extra i →
    (∀ i, extra i + (∑ y, (Fintype.card (Word b) : ℝ)⁻¹ * (R i y).vonNeumann) +
      b * Repair.jointWidth (fraction (a i)) (fraction (c (σ i))) = cost i) →
    d.rest + copyBits (copyReports σ a c h) = ∑ i, cost i := by
  letI := d.fa
  letI := d.fb
  letI := d.fc
  letI := d.db
  intro prod dims balance
  have mean := mean_residual_bits R (fun x => (d.R x).reindex e) prod
  simp only [QIT.State.vonNeumann_reindex] at mean
  unfold BellBranch.rest
  rw [dims, mean, copy_report_bits even σ a c binary h, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => balance i

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.FreshWords -/
section
/-! # Entropy contributed by the fresh words -/

namespace Noncomputability.Sampling
open Sharing Finset

private theorem deterministic_entropy {A : Type} [Fintype A] [DecidableEq A] (u : A) :
    (QIT.Classical.basisState u).vonNeumann = 0 := by
  let p (i : A) : ℝ := if u = i then 1 else 0
  have diag : (QIT.Classical.basisState u).matrix =
      Matrix.diagonal (fun i => (p i : ℂ)) := by
    ext i j : 1
    rw [QIT.Classical.basisState_matrix, Matrix.single_apply]
    by_cases h : i = j
    · subst j
      by_cases hi : u = i <;> simp [p,hi]
    · have off : ¬ (u = i ∧ u = j) := fun e => h (e.1.symm.trans e.2)
      rw [if_neg off, Matrix.diagonal_apply_ne _ h]
  rw [QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ p diag]
  have zero (i : A) : QIT.xlog2 (p i) = 0 := by
    by_cases hi : u = i <;> simp [p,hi,QIT.xlog2,QIT.log2]
  simp only [zero, sum_const_zero, neg_zero]

private theorem uniform_entropy (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    (QIT.State.maximallyMixed A).vonNeumann = QIT.log2 (Fintype.card A) := by
  let n := (Fintype.card A : ℝ)
  have hn : n ≠ 0 := by unfold n; positivity
  have diag : (QIT.State.maximallyMixed A).matrix =
      Matrix.diagonal (fun _ : A => Complex.ofReal (n⁻¹)) := by
    ext i j
    by_cases h : i = j <;> simp [h,n]
  rw [QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ (fun _ => n⁻¹) diag,
    sum_const, card_univ, nsmul_eq_mul]
  change -(n * QIT.xlog2 n⁻¹) = QIT.log2 n
  rw [QIT.xlog2, if_neg (inv_ne_zero hn), ← mul_assoc, mul_inv_cancel₀ hn, one_mul,
    QIT.log2, QIT.log2, Real.log_inv, neg_div, neg_neg]

/-- Each selected register contributes exactly b bits. This includes
the empty selection and words of length zero. -/
theorem fresh_words_entropy {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (b : ℕ) :
    (freshWords s b).vonNeumann = (s.card : ℝ) * b := by
  rw [freshWords, QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_prod,
    deterministic_entropy, add_zero, uniform_entropy]
  have size : Fintype.card (Cyclic.Words (Word b) s) = 2 ^ (b * s.card) := by
    simp only [Cyclic.Words, Word, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, ZMod.card, pow_mul]
  rw [size, Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', Nat.cast_mul, mul_comm]

end Noncomputability.Sampling
end

/- Noncomputability.ResidualFamily -/
section
/-! # Uniform local instruments for all Bell pairings -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Nomination

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

/-- Choose the two local maps before the pairing, the flags or the blocklength.
The residual states factor over pairs. Visibility matters only at switched
partners whose first mask retains the payload. -/
theorem residual_family (even : 2 ∣ b) :
    ∃ (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
      (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
      (χ : QIT.State (Rows (total b) 1)),
      StoresOutcome (sectorOperator L w V') Φ ∧
      (∀ h t, ReportsLabel (payloadProjector L w) (Pivot.readWord (some t) h) (Ψ h t)) ∧
      χ.vonNeumann = 0 ∧
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (S : Fin n → Finset Site)
        (R : Fin n → Mask.Flag (widths b)) (r : Widths n) (s : Masks n) (h : Tables b n),
        (∀ i, r i ≠ none → S i = ∅) →
        (∀ j ∈ s, ∃ t, ∀ u, Mask.retained (R j u) = switch b t u) →
        ∃ (T : Fin n → Word b → QIT.State (Mask.PairRows (total b) 1))
          (D : Rows b n → QIT.State (Fin n → Mask.PairRows (total b) 1)),
          (∀ i, PairResidual L w U V' Φ (Ψ (h.1 i)) χ (h.1 i)
            (S i) (R (σ i)) (r i) (decide (σ i ∈ s)) (T i)) ∧
          (∀ x i j, (D x).matrix i j = ∏ l, (T l (x l)).matrix (i l) (j l)) ∧
          (∀ (a c : Widths n) (E : Pivot.Edges n),
            (∀ i, .inr () ∈ S i → σ i ∈ s → a i = some true ∧ i ∉ E.image Prod.fst) →
            Function.FactorsThrough D (Pivot.copyAfter σ a c h E)) ∧
          (∑ i, pairExtra b (S i) (r i) (decide (σ i ∈ s))) +
            (∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ * (D x).vonNeumann) +
            Pivot.copyBits (Pivot.copyReports σ
              (fun i => Pivot.initialFirst (.inr ()) (S i) (r i)) (Pivot.initialSecond s) h) =
            ∑ i, Pivot.preliminaryPair (widths b) b (S i) (r i) (decide (σ i ∈ s)) := by
  obtain ⟨Φ,store,chooseReport⟩ := pair_instruments L w V'
  choose Ψ report using fun (h : Hash b) (t : Bool) => chooseReport t h
  let χ := freshWords (∅ : Finset (Fin 1)) (total b)
  have pure : χ.vonNeumann = 0 := by simp [χ, fresh_words_entropy]
  refine ⟨Φ, Ψ, χ, store, report, pure, ?_⟩
  intro n σ S R r s h activate flag
  have each (i : Fin n) := pair_residual L w U V' actU actV even Φ store (Ψ (h.1 i))
    χ pure (h.1 i) (report (h.1 i)) (S i) (R (σ i)) (r i) (decide (σ i ∈ s))
    (activate i) (fun hmem => flag (σ i) (of_decide_eq_true hmem))
  choose T localState visible balance using each
  have tensor (x : Rows b n) :
      ∃ τ : QIT.State (Fin n → Mask.PairRows (total b) 1),
        ∀ i j, τ.matrix i j = ∏ l, (T l (x l)).matrix (i l) (j l) := by
    obtain ⟨τ, mat, _⟩ := Smoothing.product_state (fun i => Purity.density (T i (x i)))
    exact ⟨Nonadditivity.FlagEntropy.toState τ, mat⟩
  choose D prod using tensor
  refine ⟨T, D, localState, prod, ?_, ?_⟩
  · intro a c E keep x y eq
    refine Pivot.residual_constant σ a c h E T D prod ?_ x y eq
    intro i
    rcases visible i with ⟨payloadKept,sw⟩ | fixed
    · exact Or.inl (keep i payloadKept (of_decide_eq_true sw))
    · exact Or.inr fixed
  · have binary (i) : Pivot.initialSecond s i ≠ some false := by
      unfold Pivot.initialSecond
      split <;> simp
    rw [mean_residual_bits T D prod, Pivot.copy_report_bits even σ _ _ binary h, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simpa only [Pivot.initialSecond, decide_eq_true_eq] using balance i

end Noncomputability.Graph
end

/- Noncomputability.WordRegisters -/
section
/-! # Dimensions of the spectator and auxiliary registers -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem row_bits (b n : ℕ) :
    QIT.log2 (Fintype.card (Rows b n)) = (n:ℝ)*b := by
  have card : Fintype.card (Rows b n) = 2^(b*n) := by
    simp [Rows, Word, ZMod.card, pow_mul]
  rw [card, Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', Nat.cast_mul, mul_comm]

private theorem count_slots {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (a : ℝ) :
    ((univ.filter P).card : ℝ) * a = ∑ i, if P i then a else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Count untouched ordinary partners and subtract only the artificial
copies introduced at isolated positions. -/
theorem BellDraw.dimensions {b n : ℕ} (σ : Equiv.Perm (Fin n)) (ω : BellDraw b n) :
    QIT.log2 (Fintype.card (BellDraw.Side σ ω)) -
      QIT.log2 (Fintype.card (BellDraw.Aux σ ω)) =
    ∑ i, Graph.pairExtra b (BellDraw.mask ω i) (BellDraw.report ω i)
      (decide (σ i ∈ BellDraw.switches ω)) := by
  unfold BellDraw.Side BellDraw.Aux
  rw [row_bits, row_bits, BellDraw.spectators, BellDraw.isolated, count_slots, count_slots,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases switched : σ i ∈ BellDraw.switches ω
  · simp [Graph.pairExtra, switched]
  by_cases kept : Sum.inr () ∈ BellDraw.mask ω i
  · have blank : BellDraw.report ω i = none := by
      by_contra h
      rw [BellDraw.eligible ω i h] at kept
      exact notMem_empty _ kept
    simp [Graph.pairExtra, switched, kept, blank]
  · simp [Graph.pairExtra, switched, kept]

/-- A fixed point always agrees. At a moved point a coincidental agreement
can suppress the second fresh string. -/
theorem BellPlan.live_subset {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (w : Flags r.n) (c : Coins m k) (x : Rows b r.n) :
    r.live w c x ⊆ r.slots w c := by
  intro j hj
  obtain ⟨rep, hit, first | ⟨ok, ne⟩⟩ := mem_filter.mp hj
  · exact mem_filter.mpr ⟨rep, hit, Or.inl first⟩
  · refine mem_filter.mpr ⟨rep, hit, Or.inr ⟨ok, ?_⟩⟩
    intro fixed
    have inv : r.π.symm (r.e j.1) = r.e j.1 := by
      rw [Equiv.symm_apply_eq]
      exact fixed.symm
    simp [agrees, inv] at ne

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.MatchedResiduals -/
section
/-! # Visibility and entropy of the matched residual state -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

/-- The same instruments implement all conditional cases. The non-nominating
flag of each retained word gives the visibility needed for the final record. -/
theorem matched_residuals {m k Δ : ℕ} {p F : ℝ}
    (r : BellPlan m k Δ b p F) (even : 2 ∣ b) :
    ∃ (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
      (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
      (χ : QIT.State (Rows (total b) 1))
      (T : BellChoice b r.n → Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
      (D : BellChoice b r.n → Residual b r.n),
      StoresOutcome (sectorOperator L w V') Φ ∧
      (∀ h t, ReportsLabel (payloadProjector L w) (readWord (some t) h) (Ψ h t)) ∧
      χ.vonNeumann = 0 ∧
      ∀ a : BellChoice b r.n,
        (∀ i, PairResidual L w U V' Φ (Ψ (a.table.1 i)) χ (a.table.1 i)
          (BellDraw.mask a.draw i) (a.second (r.π i)) (BellDraw.report a.draw i)
          (decide (r.π i ∈ BellDraw.switches a.draw)) (T a i)) ∧
        (∀ x i j, (D a x).matrix i j = ∏ l, (T a l (x l)).matrix (i l) (j l)) ∧
        Function.FactorsThrough (D a) (r.record a.flag a.table) ∧ r.balance a (D a) := by
  obtain ⟨Φ, Ψ, χ, store, reportLaw, pure, build⟩ := residual_family L w U V' actU actV even
  have pairs (a : BellChoice b r.n) := build r.n r.π (BellDraw.mask a.draw) a.second
    (BellDraw.report a.draw) (BellDraw.switches a.draw) a.table
    (BellDraw.eligible a.draw) a.switched
  choose T D state prod visible budget using pairs
  refine ⟨Φ, Ψ, χ, T, D, store, reportLaw, pure, fun a => ⟨state a, prod a, ?_, ?_⟩⟩
  · unfold BellPlan.record
    apply visible a
    intro i kept _
    exact r.retained_visible a.flag i
      (BellDraw.retained_passive a.draw a.markX a.markY a.keepX a.keepY a.offerX a.offerY i kept)
  · unfold BellPlan.balance
    rw [BellDraw.dimensions]
    exact budget a

end Noncomputability.Graph
end

/- Noncomputability.UniformMarginals -/
section
/-! # Marginals and classical blocks of uniform mixtures -/

namespace Noncomputability.Sampling
open Finset ReferencePurity

theorem uniform_prod_marginals {A B X : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
    (ρ : QIT.State (A × B)) (S : X → QIT.State A) (T : X → QIT.State B)
    (mix : ρ.matrix = ∑ x, (Fintype.card X : ℝ)⁻¹ • ((S x).prod (T x)).matrix) :
    ρ.marginalA.matrix = ∑ x, (Fintype.card X : ℝ)⁻¹ • (S x).matrix ∧
    ρ.marginalB.matrix = ∑ x, (Fintype.card X : ℝ)⁻¹ • (T x).matrix := by
  constructor
  · change QIT.partialTraceB ρ.matrix = _
    rw [mix]
    ext i j : 1
    simp only [QIT.partialTraceB, Matrix.sum_apply, Matrix.smul_apply]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← smul_sum]
    exact congrArg (fun M : Matrix A A ℂ => (Fintype.card X : ℝ)⁻¹ • M i j)
      (QIT.State.partialTraceB_prod (S x) (T x))
  · change QIT.partialTraceA ρ.matrix = _
    rw [mix]
    ext i j : 1
    simp only [QIT.partialTraceA, Matrix.sum_apply, Matrix.smul_apply]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← smul_sum]
    exact congrArg (fun M : Matrix B B ℂ => (Fintype.card X : ℝ)⁻¹ • M i j)
      (QIT.State.partialTraceA_prod (S x) (T x))

theorem uniform_record_blocks {Y B X : Type}
    [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] [Fintype X]
    (ρ : QIT.State (Y × B)) (g : X → Y) (D : X → QIT.State B)
    (mix : ρ.matrix = ∑ x, (Fintype.card X : ℝ)⁻¹ •
      ((QIT.Classical.basisState (g x)).prod (D x)).matrix) (i j : Y) :
    block ρ.matrix i j = if i = j then
      ∑ x, if g x = i then (Fintype.card X : ℝ)⁻¹ • (D x).matrix else 0 else 0 := by
  rw [mix]
  ext u v : 1
  by_cases h : i = j
  · rw [if_pos h]
    subst j
    simp only [block, Matrix.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : g x = i <;> simp [hx]
  · simp only [if_neg h, block, Matrix.sum_apply, Matrix.zero_apply]
    refine sum_eq_zero fun x _ => ?_
    have ne : ¬(g x = i ∧ g x = j) := fun p => h (p.1.symm.trans p.2)
    simp [ne]

end Noncomputability.Sampling
end

/- Noncomputability.FreshDiagonal -/
section
/-! # The classical law of freshly prepared output strings -/

namespace Noncomputability.Sampling
open Sharing Finset

/-- The state of the fresh strings is diagonal in the original register
order, and every word outside the selected positions vanishes. -/
theorem fresh_diagonal {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (b : ℕ) :
    ∃ q : (I → Word b) → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1 ∧
      (∀ x, q x ≠ 0 → ∀ j ∉ s, x j = 0) ∧
      (freshWords s b).matrix = Matrix.diagonal (fun x => (q x : ℂ)) := by
  let e := Cyclic.cut (Word b) s
  let q (x : I → Word b) :=
    if 0 = (e x).2 then (Fintype.card (Cyclic.Words (Word b) s) : ℝ)⁻¹ else 0
  have diag : (freshWords s b).matrix = Matrix.diagonal (fun x => (q x : ℂ)) := by
    ext x y : 1
    change (QIT.State.maximallyMixed (Cyclic.Words (Word b) s)).matrix (e x).1 (e y).1 *
      (QIT.Classical.basisState (0 : Cyclic.Words (Word b) sᶜ)).matrix (e x).2 (e y).2 = _
    rw [QIT.State.maximallyMixed_matrix, Matrix.smul_apply, Matrix.one_apply,
      QIT.Classical.basisState_matrix, Matrix.single_apply]
    by_cases h : x = y
    · subst y
      by_cases hx : 0 = (e x).2 <;> simp [q, hx]
    · rw [Matrix.diagonal_apply_ne _ h]
      by_cases he : (e x).1 = (e y).1
      · have nz : ¬ (0 = (e x).2 ∧ 0 = (e y).2) :=
          fun hz => h (e.injective (Prod.ext he (hz.1.symm.trans hz.2)))
        rw [if_neg nz, mul_zero]
      · rw [if_neg he, smul_zero, zero_mul]
  refine ⟨q, fun x => ite_nonneg (by positivity) le_rfl, ?_, ?_, diag⟩
  · have mass := (freshWords s b).trace_eq_one
    rw [diag, Matrix.trace_diagonal, ← Complex.ofReal_sum] at mass
    exact Complex.ofReal_injective (mass.trans Complex.ofReal_one.symm)
  · intro x hx j hj
    have zero : 0 = (e x).2 := by
      by_contra h
      exact hx (if_neg h)
    exact congrFun zero.symm ⟨j, mem_compl.mpr hj⟩

end Noncomputability.Sampling
end

/- Noncomputability.WordBranch -/
section
/-! # The marginals of the uniform Bell output -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Trace out the spectator before reading the other two marginals.
The spectator and the live set can both depend on the uniform input. -/
theorem word_marginals {m k b n : ℕ} {Y B C : Type} [Fintype Y] [DecidableEq Y]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (g : Rows b n → Y) (live : Rows b n → Finset (Slot m k))
    (D : Rows b n → QIT.State B) (side : Rows b n → QIT.State C) :
    let ρ := wordOutput g live D side
    ρ.marginalB.marginalA.matrix =
      ∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ • (freshWords (live x) b).matrix ∧
    ∀ i j, ReferencePurity.block ρ.marginalB.marginalB.matrix i j =
      if i = j then ∑ x, if g x = i then
        (Fintype.card (Rows b n) : ℝ)⁻¹ • (D x).matrix else 0 else 0 := by
  intro ρ
  let W (x) := freshWords (live x) b
  let R (x) := (QIT.Classical.basisState (g x)).prod (D x)
  have h := (uniform_prod_marginals ρ side (fun x => (W x).prod (R x)) rfl).2
  obtain ⟨fresh, kept⟩ := uniform_prod_marginals ρ.marginalB W R h
  exact ⟨fresh, uniform_record_blocks _ g D kept⟩

theorem live_word_distribution {m k b n : ℕ} (live : Rows b n → Finset (Slot m k))
    (s : Finset (Slot m k)) (support : ∀ x, live x ⊆ s) :
    ∃ μ : Strings m k b → ℝ, (∀ z, 0 ≤ μ z) ∧ (∑ z, μ z) = 1 ∧
      (∀ z, μ z ≠ 0 → ∀ j ∉ s, z j = 0) ∧
      (∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ • (freshWords (live x) b).matrix) =
        Matrix.diagonal (fun z => (μ z : ℂ)) := by
  choose q nn one off diag using fun x => fresh_diagonal (live x) b
  let u := (Fintype.card (Rows b n) : ℝ)⁻¹
  let μ (z : Strings m k b) := ∑ x, u * q x z
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · exact fun z => sum_nonneg fun x _ => mul_nonneg (by unfold u; positivity) (nn x z)
  · unfold μ
    rw [sum_comm]
    simp only [← mul_sum, one, mul_one, sum_const, card_univ, nsmul_eq_mul, u,
      mul_inv_cancel₀ (by positivity : (Fintype.card (Rows b n) : ℝ) ≠ 0)]
  · intro z positive j outside
    by_contra ne
    apply positive
    refine sum_eq_zero fun x _ => ?_
    have zero : q x z = 0 := by
      by_contra hz
      exact ne (off x z hz j (fun h => outside (support x h)))
    rw [zero, mul_zero]
  · ext i j : 1
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      simp only [diag, Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul,
        μ, u, Complex.ofReal_sum, Complex.ofReal_mul]
    · simp [diag, Matrix.diagonal_apply_ne _ h]

/-- The auxiliary copy entropy and spectator dimension enter with
opposite signs. The residual state is fixed by the surviving record. -/
theorem word_branch {m k b n : ℕ} {Y B C : Type} [Fintype Y] [DecidableEq Y]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (A : Type) [Fintype A] (g : Rows b n → Y) (live : Rows b n → Finset (Slot m k))
    (D : Rows b n → QIT.State B) (side : Rows b n → QIT.State C) (s : Finset (Slot m k))
    (support : ∀ x, live x ⊆ s) (visible : Function.FactorsThrough D g) (t : ℝ)
    (entropy : (wordOutput g live D side).vonNeumann = t + QIT.log2 (Fintype.card A)) :
    ∃ d : BellBranch g s t, d.rest =
      QIT.log2 (Fintype.card C) - QIT.log2 (Fintype.card A) +
        ∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ * (D x).vonNeumann := by
  obtain ⟨fresh, kept⟩ := word_marginals g live D side
  obtain ⟨μ, nn, one, off, diag⟩ := live_word_distribution live s support
  exact ⟨{ A := A, B := B, C := C
           joint := wordOutput g live D side
           entropy := entropy
           μ := μ, nn := nn, mass := one, support := off
           fresh := fresh.trans diag
           R := D
           constant := fun _ _ eq => visible eq
           blocks := kept }, rfl⟩

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RunModel -/
section
/-! # Runs of four distinct consecutive arrows -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Classical

abbrev Four (n : ℕ) := Fin 4 → Fin n × Fin n

/-- Each arrow leads to the next under the matching. The run may close
at the fourth step but it cannot repeat an arrow. -/
def runs {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Edges n) : Finset (Four n) :=
  univ.filter fun w => Function.Injective w ∧ (∀ i, w i ∈ E) ∧
    ∀ i j : Fin 4, j.val = i.val + 1 → (w i).2 = σ (w j).1

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.Cluster -/
section
/-! # Components of the comparison graph on matched vertices -/

namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {E C D : Edges n} {i : Fin n}

theorem vertices_mono (sub : C ⊆ D) : vertices σ C ⊆ vertices σ D := by
  intro j hj
  obtain ⟨e,he,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨e, sub he, hj⟩

/-- Take the smallest closed edge set incident to i. If it had a
proper nonempty part with no boundary, either that part or its
complement would be a smaller closed set incident to i. -/
theorem component_exists (hi : i ∈ vertices σ E) :
    ∃ C, Component σ E C ∧ i ∈ vertices σ C := by
  let good (S : Edges n) := S ⊆ E ∧ i ∈ vertices σ S ∧
    ∀ e ∈ E, ∀ j ∈ ends σ e, j ∈ vertices σ S → e ∈ S
  let sets := univ.filter good
  have start : E ∈ sets :=
    mem_filter.mpr ⟨mem_univ _, Subset.rfl, hi, fun _ he _ _ _ => he⟩
  obtain ⟨C,hC,least⟩ := exists_min_image sets card ⟨E,start⟩
  obtain ⟨sub,inc,closed⟩ := (mem_filter.mp hC).2
  have minimal {S} (lt : S ⊂ C) (ok : good S) : False :=
    (card_lt_card lt).not_ge (least S (mem_filter.mpr ⟨mem_univ _,ok⟩))
  obtain ⟨e,he,hie⟩ := mem_biUnion.mp inc
  refine ⟨C, ⟨sub, ⟨e,he⟩, ?_, closed⟩, inc⟩
  intro A ha nonempty proper
  by_contra no
  by_cases hit : i ∈ vertices σ A
  · refine minimal (Finset.ssubset_iff_subset_ne.mpr ⟨ha,proper⟩) ⟨ha.trans sub,hit,?_⟩
    intro f hf j hj hjA
    by_contra absent
    have hfC := closed f hf j hj (vertices_mono ha hjA)
    exact no ⟨f,mem_sdiff.mpr ⟨hfC,absent⟩,j,hj,hjA⟩
  · refine minimal (sdiff_ssubset ha nonempty) ⟨sdiff_subset.trans sub,?_,?_⟩
    · have outside : e ∉ A := fun h => hit (mem_biUnion.mpr ⟨e,h,hie⟩)
      exact mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨he,outside⟩,hie⟩
    · intro f hf j hj hjB
      have hfC := closed f hf j hj (vertices_mono sdiff_subset hjB)
      refine mem_sdiff.mpr ⟨hfC,fun hfA => ?_⟩
      obtain ⟨g,hg,hjg⟩ := mem_biUnion.mp hjB
      exact no ⟨g,hg,j,hjg,mem_biUnion.mpr ⟨f,hfA,hj⟩⟩

private theorem contained (hc : Component σ E C) (hd : Component σ E D)
    (hi : i ∈ vertices σ C) (hj : i ∈ vertices σ D) : C ⊆ D := by
  obtain ⟨e,he,hie⟩ := mem_biUnion.mp hi
  have meet : (C ∩ D).Nonempty :=
    ⟨e,mem_inter.mpr ⟨he, hd.closed e (hc.sub he) i hie hj⟩⟩
  by_contra h
  have proper : C ∩ D ≠ C := fun eq => h (eq ▸ (show C ∩ D ⊆ D from inter_subset_right))
  obtain ⟨f,hf,j,hj,hj'⟩ := hc.conn _ inter_subset_left meet proper
  obtain ⟨inC,out⟩ := mem_sdiff.mp hf
  have inD := hd.closed f (hc.sub inC) j hj (vertices_mono inter_subset_right hj')
  exact out (mem_inter.mpr ⟨inC,inD⟩)

/-- Two components sharing a matched vertex coincide. -/
theorem Component.eq_of_mem (hc : Component σ E C) (hd : Component σ E D)
    (hi : i ∈ vertices σ C) (hj : i ∈ vertices σ D) : C = D :=
  Subset.antisymm (contained hc hd hi hj) (contained hd hc hj hi)

theorem component_cluster (hc : Component σ E C) (hi : i ∈ vertices σ C) :
    cluster σ E i = C := by
  ext e
  constructor
  · intro h
    obtain ⟨_,D,hd,hj,he⟩ := mem_filter.mp h
    exact (hd.eq_of_mem hc hj hi) ▸ he
  · exact fun he => mem_filter.mpr ⟨hc.sub he,C,hc,hi,he⟩

theorem cluster_component (hi : i ∈ vertices σ E) : Component σ E (cluster σ E i) := by
  obtain ⟨C,hc,hj⟩ := component_exists hi
  rwa [component_cluster hc hj]

theorem cluster_mem (hi : i ∈ vertices σ E) : i ∈ vertices σ (cluster σ E i) := by
  obtain ⟨C,hc,hj⟩ := component_exists hi
  rwa [component_cluster hc hj]

theorem cluster_empty (hi : i ∉ vertices σ E) : cluster σ E i = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun e h => ?_
  obtain ⟨_,C,hc,hj,_⟩ := mem_filter.mp h
  exact hi (vertices_mono hc.sub hj)

theorem cluster_removed (hc : Component σ E C) (hi : i ∈ vertices σ C) :
    cluster σ (E \ C) i = ∅ := by
  apply cluster_empty
  intro h
  obtain ⟨e,he,hie⟩ := mem_biUnion.mp h
  obtain ⟨inE,out⟩ := mem_sdiff.mp he
  exact out (hc.closed e inE i hie hi)

/-- Deleting a component leaves every other cluster unchanged. -/
theorem cluster_away (hc : Component σ E C) (hi : i ∉ vertices σ C) :
    cluster σ (E \ C) i = cluster σ E i := by
  by_cases inc : i ∈ vertices σ E
  · have hd := cluster_component inc
    have hj := cluster_mem inc
    refine component_cluster ⟨?_,hd.nonempty,hd.conn,?_⟩ hj
    · intro e he
      refine mem_sdiff.mpr ⟨hd.sub he,fun h => ?_⟩
      have left : e.1 ∈ ends σ e := by simp [ends]
      have eq := hd.eq_of_mem hc (mem_biUnion.mpr ⟨e,he,left⟩) (mem_biUnion.mpr ⟨e,h,left⟩)
      exact hi (eq ▸ hj)
    · exact fun e he => hd.closed e (mem_sdiff.mp he).1
  · rw [cluster_empty inc]
    exact cluster_empty fun h => inc (vertices_mono sdiff_subset h)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RunWindow -/
section
/-! # Covering the arrows of a long component by runs of length four -/

namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {E C : Edges n}

theorem mem_runs {w : Four n} :
    w ∈ runs σ E ↔ Function.Injective w ∧ (∀ i, w i ∈ E) ∧
      ∀ i j : Fin 4, j.val = i.val + 1 → (w i).2 = σ (w j).1 := by
  rw [runs, mem_filter, and_iff_right (mem_univ _)]

/-- Start at the given arrow if four arrows remain, and otherwise use
the final four. Neither case needs to wrap around a closed component. -/
theorem run_window (L : Trace σ C) (many : 4 ≤ C.card) (sub : C ⊆ E)
    {e : Fin n × Fin n} (he : e ∈ C) :
    ∃ w ∈ runs σ E, ∃ k, w k = e := by
  let p := L.order.symm ⟨e,he⟩
  let start := min p.val (C.card - 4)
  let idx (k : Fin 4) : Fin C.card := ⟨start + k.val, by unfold start; omega⟩
  let w : Four n := fun k => (L.order (idx k)).val
  have member : w ∈ runs σ E := by
    refine mem_runs.mpr ⟨?_, fun i => sub (L.order (idx i)).property, ?_⟩
    · intro i j eq
      have h : idx i = idx j := L.order.injective (Subtype.ext eq)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    · intro i j next
      exact L.step (idx i) (idx j) (by simp [idx, next, Nat.add_assoc])
  let k : Fin 4 := ⟨p.val - start, by unfold start; omega⟩
  have at_p : idx k = p := Fin.ext (Nat.add_sub_of_le (min_le_left _ _))
  refine ⟨w,member,k,?_⟩
  simp [w, at_p, p]

/-- Count the union of the four positions of all runs. A trace need
only be exhibited for components with at least four arrows. -/
theorem run_bound_of_traces
    (trace : ∀ C, Component σ E C → 4 ≤ C.card → Nonempty (Trace σ C)) :
    (E.filter fun e => 4 ≤ (cluster σ E e.1).card).card ≤ 4 * (runs σ E).card := by
  let edges (w : Four n) := univ.image w
  have cover : (E.filter fun e => 4 ≤ (cluster σ E e.1).card) ⊆
      (runs σ E).biUnion edges := by
    intro e h
    obtain ⟨he,many⟩ := mem_filter.mp h
    have left : e.1 ∈ ends σ e := by simp [ends]
    have inc : e.1 ∈ vertices σ E := mem_biUnion.mpr ⟨e,he,left⟩
    have hc := cluster_component inc
    obtain ⟨L⟩ := trace _ hc many
    have here := hc.closed e he e.1 left (cluster_mem inc)
    obtain ⟨w,hw,k,eq⟩ := run_window L many hc.sub here
    exact mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨k,mem_univ _,eq⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _w ∈ runs σ E, 4 := by
      exact sum_le_sum fun w _ => card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    _ = _ := by simp [Nat.mul_comm]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TraceExist -/
section
/-! # Ordering the arrows of a simple connected component -/

namespace Noncomputability.Sampling.Pivot
open Finset

variable {n k : ℕ} {σ : Equiv.Perm (Fin n)} {C : Edges n}

private def Walk (σ : Equiv.Perm (Fin n)) (C : Edges n) (k : ℕ) : Prop :=
  ∃ w : Fin k → ↥C, Function.Injective w ∧
    ∀ i j : Fin k, j.val = i.val + 1 → (w i).val.2 = σ (w j).val.1

section
variable (simpC : Simple C) (w : Fin k → ↥C) (inj : Function.Injective w)
    (step : ∀ i j : Fin k, j.val = i.val + 1 → (w i).val.2 = σ (w j).val.1)
    (e : ↥C) (fresh : e ∉ Set.range w)
include simpC inj step fresh

/-- A new arrow pointing into the walk can meet only its first arrow,
since every later arrow already has a predecessor. -/
private theorem prepend (j : Fin k) (adj : e.val.2 = σ (w j).val.1) : Walk σ C (k+1) := by
  have first : j.val = 0 := by
    by_contra ne
    let i : Fin k := ⟨j.val - 1, by omega⟩
    have next := step i j (by unfold i; simp; omega)
    exact fresh ⟨i, Subtype.ext (simpC.head _ (w i).property _ e.property (next.trans adj.symm))⟩
  refine ⟨Fin.cons e w, Fin.cons_injective_of_injective fresh inj, ?_⟩
  intro a b h
  cases b using Fin.cases with
  | zero => simp at h
  | succ b =>
    cases a using Fin.cases with
    | zero =>
      have eq : b = j := Fin.ext (by simp at h; omega)
      simpa only [Fin.cons_zero, Fin.cons_succ, eq] using adj
    | succ a =>
      simp only [Fin.cons_succ]
      exact step a b (by simpa using h)

/-- A new arrow leaving the walk can meet only its last arrow,
since every earlier arrow already has a successor. -/
private theorem append (j : Fin k) (adj : (w j).val.2 = σ e.val.1) : Walk σ C (k+1) := by
  have last : j.val + 1 = k := by
    by_contra ne
    let i : Fin k := ⟨j.val + 1, by omega⟩
    have same := σ.injective ((step j i rfl).symm.trans adj)
    exact fresh ⟨i, Subtype.ext (simpC.tail _ (w i).property _ e.property same)⟩
  refine ⟨Fin.snoc w e, Fin.snoc_injective_of_injective inj fresh, ?_⟩
  intro a b h
  cases a using Fin.lastCases with
  | last => simp only [Fin.val_last] at h; omega
  | cast a =>
    cases b using Fin.lastCases with
    | last =>
      have eq : a = j := Fin.ext (by simp only [Fin.val_last,Fin.val_castSucc] at h; omega)
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, eq] using adj
    | cast b =>
      simp only [Fin.snoc_castSucc]
      exact step a b h

end

/-- Connectedness gives a new arrow meeting the current walk whenever
the walk omits any arrow. Simplicity determines the end to extend. -/
private theorem extend_walk (simpC : Simple C) (hc : Connected σ C)
    (hk : 0 < k) (short : k < C.card) (path : Walk σ C k) : Walk σ C (k+1) := by
  obtain ⟨w,inj,step⟩ := path
  let A := univ.image fun j => (w j).val
  have sub : A ⊆ C := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact (w j).property
  have small : A.card ≤ k := card_image_le.trans (by simp)
  have start : A.Nonempty := ⟨_,mem_image_of_mem _ (mem_univ (⟨0,hk⟩ : Fin k))⟩
  obtain ⟨a,ha,i,hi,hv⟩ := hc A sub start (fun eq => (small.trans_lt short).ne (congrArg card eq))
  obtain ⟨haC,out⟩ := mem_sdiff.mp ha
  let e : ↥C := ⟨a,haC⟩
  have fresh : e ∉ Set.range w := by
    rintro ⟨j,eq⟩
    exact out (mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val eq⟩)
  obtain ⟨f,hf,hj⟩ := mem_biUnion.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  change i ∈ ends σ e.val at hi
  simp only [ends,mem_insert,mem_singleton] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (fresh ⟨j,Subtype.ext (simpC.tail _ (w j).property _ e.property
      (hj.symm.trans hi))⟩).elim
  · exact append simpC w inj step e fresh j (σ.symm_apply_eq.mp (hj.symm.trans hi))
  · exact prepend simpC w inj step e fresh j (σ.symm_apply_eq.mp (hi.symm.trans hj))
  · exact (fresh ⟨j,Subtype.ext (simpC.head _ (w j).property _ e.property
      (σ.symm.injective (hj.symm.trans hi)))⟩).elim

/-- A simple connected nonempty set of arrows is traversed by one
linear order. The last arrow may return to the start. -/
theorem trace_exists (simpC : Simple C) (hc : Connected σ C) (hne : C.Nonempty) :
    Nonempty (Trace σ C) := by
  have walk (l : ℕ) (hl : l+1 ≤ C.card) : Walk σ C (l+1) := by
    induction l with
    | zero =>
      obtain ⟨e,he⟩ := hne
      exact ⟨fun _ => ⟨e,he⟩,fun i j _ => Fin.ext (by omega),fun i j h => by omega⟩
    | succ l ih =>
      exact extend_walk simpC hc (Nat.succ_pos _) hl (ih (Nat.le_of_succ_le hl))
  have pos := card_pos.mpr hne
  have full : Walk σ C C.card := by
    simpa only [Nat.sub_add_cancel pos] using walk (C.card-1) (by omega)
  obtain ⟨w,inj,step⟩ := full
  have bij := (Fintype.bijective_iff_injective_and_card w).mpr ⟨inj,by simp⟩
  exact ⟨⟨pos, Equiv.ofBijective w bij, step⟩⟩

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RunBound -/
section
/-! # Deterministic tail estimate for the comparison graph -/

namespace Noncomputability.Sampling.Pivot

/-- A component of length at least four has at least one distinct
four-arrow run per four arrows, averaged over the component. -/
theorem run_bound {n : ℕ} {σ : Equiv.Perm (Fin n)} {E : Edges n} (simple : Simple E) :
    (E.filter fun e => 4 ≤ (cluster σ E e.1).card).card ≤ 4 * (runs σ E).card := by
  refine run_bound_of_traces fun C hc _ => trace_exists ?_ hc.conn hc.nonempty
  exact ⟨fun e he f hf => simple.tail e (hc.sub he) f (hc.sub hf),
    fun e he f hf => simple.head e (hc.sub he) f (hc.sub hf)⟩

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PieceTotal -/
section
/-! # Summing the comparison credits over connected components -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {E C : Edges n}

theorem piece_component (h : C ∈ pieces σ E) : Component σ E C := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact cluster_component (mem_biUnion.mpr ⟨e,he,by simp [ends]⟩)

/-- Grouping by the component of the tail counts every edge exactly once. -/
theorem sum_pieces {M : Type} [AddCommMonoid M] (σ : Equiv.Perm (Fin n)) (E : Edges n)
    (f : Fin n × Fin n → M) :
    (∑ C ∈ pieces σ E, ∑ e ∈ C, f e) = ∑ e ∈ E, f e := by
  let key (e : Fin n × Fin n) := cluster σ E e.1
  have into (e) (he : e ∈ E) : key e ∈ pieces σ E := mem_image_of_mem _ he
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to into f)
  refine sum_congr rfl fun C hC => ?_
  have hc := piece_component hC
  have fiber : E.filter (fun e => key e = C) = C := by
    ext e
    have left : e.1 ∈ ends σ e := by simp [ends]
    constructor
    · intro h
      obtain ⟨he,eq⟩ := mem_filter.mp h
      apply hc.closed e he e.1 left
      rw [← eq]
      exact cluster_mem (mem_biUnion.mpr ⟨e,he,left⟩)
    · intro he
      exact mem_filter.mpr ⟨hc.sub he, component_cluster hc (mem_biUnion.mpr ⟨e,he,left⟩)⟩
  rw [fiber]

theorem toll_nonneg (σ : Equiv.Perm (Fin n)) (a c : Widths n) (C : Edges n) :
    0 ≤ toll σ a c C := by
  have nn (x : Option Bool) : 0 ≤ fraction x := by
    rcases x with _ | ⟨_|_⟩ <;> norm_num [fraction]
  unfold toll
  split
  · unfold Trace.penalty
    split
    · exact zero_le_one
    · exact mul_nonneg (nn _) (nn _)
  · exact le_rfl

/-- Short components receive their guaranteed credits. The remaining
components cost at most four times the number of four-arrow runs. -/
theorem net_le_credit (simple : Simple E) (a c : Widths n) (g : Fin n × Fin n → ℝ)
    (nn : ∀ e ∈ E, 0 ≤ g e)
    (short : ∀ C, Component σ E C → C.card ≤ 3 →
      (C.card : ℝ) - toll σ a c C ≤ ∑ e ∈ C, g e) :
    netWidth σ a c E - 4 * ((runs σ E).card : ℝ) ≤ ∑ e ∈ E, g e := by
  let long (e : Fin n × Fin n) : ℝ := if 4 ≤ (cluster σ E e.1).card then 1 else 0
  have step (C) (hC : C ∈ pieces σ E) : (C.card : ℝ) - toll σ a c C ≤
      (∑ e ∈ C, g e) + ∑ e ∈ C, long e := by
    have hc := piece_component hC
    by_cases small : C.card ≤ 3
    · exact (short C hc small).trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl))
    have unit (e) (he : e ∈ C) : long e = 1 := by
      have inc : e.1 ∈ vertices σ C := mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
      unfold long
      rw [component_cluster hc inc, if_pos (by omega)]
    have count : (∑ e ∈ C, long e) = (C.card : ℝ) := by
      rw [sum_congr rfl unit]
      simp
    rw [count]
    exact (sub_le_self _ (toll_nonneg σ a c C)).trans
      (le_add_of_nonneg_left (sum_nonneg fun e he => nn e (hc.sub he)))
  have count : (∑ C ∈ pieces σ E, (C.card : ℝ)) = E.card := by
    simpa using sum_pieces σ E (fun _ => (1 : ℝ))
  have total := sum_le_sum step
  rw [sum_sub_distrib, count, sum_add_distrib, sum_pieces, sum_pieces] at total
  have tail : (∑ e ∈ E, long e) ≤ 4 * ((runs σ E).card : ℝ) := by
    unfold long
    rw [sum_boole]
    exact_mod_cast run_bound (σ := σ) simple
  exact sub_le_iff_le_add.mpr (total.trans (add_le_add le_rfl tail))

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CopyCover -/
section
/-! # All invisible shifts are constant on components -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n b : ℕ} {σ : Equiv.Perm (Fin n)} {E C : Edges n}

/-- If all differences vanish, connected vertices have the same label. -/
private theorem piece_constant (hc : Component σ E C) (x : Rows b n)
    (eq : ∀ e ∈ E, x e.1 = x (σ.symm e.2)) :
    ∃ u : Word b, ∀ i ∈ vertices σ C, x i = u := by
  obtain ⟨e,he⟩ := hc.nonempty
  let A := C.filter fun d => x d.1 = x e.1
  have incident (d) (hd : d ∈ C) (i) (hi : i ∈ ends σ d) : x i = x d.1 := by
    rcases mem_insert.mp hi with rfl | h
    · rfl
    · rw [mem_singleton.mp h,eq d (hc.sub hd)]
  have all : A = C := by
    by_contra proper
    obtain ⟨d,hd,i,hi,ha⟩ := hc.conn A (filter_subset _ _) ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩ proper
    obtain ⟨p,hp,hpi⟩ := mem_biUnion.mp ha
    obtain ⟨hp',same⟩ := mem_filter.mp hp
    obtain ⟨hd',notin⟩ := mem_sdiff.mp hd
    exact notin (mem_filter.mpr ⟨hd',(incident d hd' i hi).symm.trans
      ((incident p hp' i hpi).trans same)⟩)
  refine ⟨x e.1,fun i hi => ?_⟩
  obtain ⟨d,hd,hi⟩ := mem_biUnion.mp hi
  exact (incident d hd i hi).trans (mem_filter.mp (show d ∈ A from all.symm ▸ hd)).2

private theorem free_value (hc : Component σ E C) (a c : Widths n)
    (h : Tables b n) (x : Rows b n) (hx : copyAfter σ a c h E x = 0) :
    ∃ u : FreeShift σ a c h C, ∀ i ∈ vertices σ C, x i = u.val := by
  obtain ⟨eq,left,right⟩ := (copy_after_zero σ a c h E x).mp hx
  obtain ⟨u,hu⟩ := piece_constant hc x eq
  refine ⟨⟨u,?_,?_⟩,hu⟩
  · intro i hi unused
    rw [← hu i hi]
    apply left
    intro used
    obtain ⟨e,he,rfl⟩ := mem_image.mp used
    exact unused (mem_image_of_mem _ (hc.closed e he e.1 (by simp [ends]) hi))
  · intro j hj unused
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have inside : σ.symm (σ i) ∈ vertices σ C := by simpa using hi
    rw [← hu _ inside]
    apply right
    intro used
    obtain ⟨e,he,link⟩ := mem_image.mp used
    have heC := hc.closed e he i (by simp [ends,link]) hi
    exact unused (mem_image.mpr ⟨e,heC,link⟩)

/-- The shifts exhaust all pre-comparison observations on the kernel of
the final one. Off the graph both observations have the original ports. -/
theorem copy_cover {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (E : Edges n) (t : Shifts σ a c h E → Rows b n)
    (hidden : ∀ z, copyAfter σ a c h E (t z) = 0)
    (onPiece : ∀ z (C : ↥(pieces σ E)), ∀ i ∈ vertices σ C.val, t z i = (z C).val)
    (x : Rows b n) (hx : copyAfter σ a c h E x = 0) :
    ∃ z, copyReports σ a c h x = copyReports σ a c h (t z) := by
  choose z values using fun C : ↥(pieces σ E) => free_value (piece_component C.property) a c h x hx
  have same (i : Fin n) (hi : i ∈ vertices σ E) : x i = t z i := by
    obtain ⟨C,hc,hv⟩ := component_exists hi
    obtain ⟨e,he⟩ := hc.nonempty
    have inside : e.1 ∈ vertices σ C := mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
    let w : ↥(pieces σ E) := ⟨C,mem_image.mpr ⟨e,hc.sub he,component_cluster hc inside⟩⟩
    exact (values w i hv).trans (onPiece z w i hv).symm
  have left := (copy_after_zero σ a c h E x).mp hx
  have right := (copy_after_zero σ a c h E (t z)).mp (hidden z)
  refine ⟨z,Prod.ext ?_ ?_⟩
  · funext i
    change readWord (a i) (h.1 i) (x i) = readWord (a i) (h.1 i) (t z i)
    by_cases hi : i ∈ E.image Prod.fst
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      rw [same e.1 (mem_biUnion.mpr ⟨e,he,by simp [ends]⟩)]
    · exact (left.2.1 i hi).trans (right.2.1 i hi).symm
  · funext j
    change readWord (c j) (h.2 j) (x (σ.symm j)) = readWord (c j) (h.2 j) (t z (σ.symm j))
    by_cases hj : j ∈ E.image Prod.snd
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      rw [same (σ.symm e.2) (mem_biUnion.mpr ⟨e,he,by simp [ends]⟩)]
    · exact (left.2.2 j hj).trans (right.2.2 j hj).symm

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CopyShifts -/
section
/-! # Independent invisible shifts on comparison components -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A common shift on each component cancels in all differences. Before
the comparisons, a full report at any tail determines that shift. -/
theorem copy_shifts {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (E : Edges n) (full : ∀ e ∈ E, a e.1 = some true) :
    ∃ t : Shifts σ a c h E → Rows b n, (∀ z, copyAfter σ a c h E (t z) = 0) ∧
      Function.Injective (fun z => copyReports σ a c h (t z)) ∧
      ∀ z (C : ↥(pieces σ E)), ∀ i ∈ vertices σ C.val, t z i = (z C).val := by
  have mem_piece {i : Fin n} (hi : i ∈ vertices σ E) : cluster σ E i ∈ pieces σ E := by
    have hc := cluster_component hi
    obtain ⟨e,he⟩ := hc.nonempty
    have inside : e.1 ∈ vertices σ (cluster σ E i) :=
      mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
    exact mem_image.mpr ⟨e,hc.sub he,component_cluster hc inside⟩
  let t (z : Shifts σ a c h E) (i : Fin n) : Word b :=
    if hi : i ∈ vertices σ E then (z ⟨_,mem_piece hi⟩).val else 0
  have on_piece (z : Shifts σ a c h E) (C : ↥(pieces σ E)) (i : Fin n)
      (hi : i ∈ vertices σ C.val) : t z i = (z C).val := by
    have hc := piece_component C.property
    dsimp only [t]
    rw [dif_pos (vertices_mono hc.sub hi)]
    exact congrArg (fun D : ↥(pieces σ E) => (z D).val) (Subtype.ext (component_cluster hc hi))
  refine ⟨t,?_,?_,on_piece⟩
  · intro z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext e
      change (if e ∈ E then t z e.1 - t z (σ.symm e.2) else 0) = 0
      by_cases he : e ∈ E
      · have tail : e.1 ∈ ends σ e := by simp [ends]
        have hv : e.1 ∈ vertices σ E := mem_biUnion.mpr ⟨e,he,tail⟩
        let C : ↥(pieces σ E) := ⟨_,mem_piece hv⟩
        have hi : e.1 ∈ vertices σ C.val := cluster_mem hv
        have edge := (piece_component C.property).closed e he e.1 tail hi
        have hj : σ.symm e.2 ∈ vertices σ C.val :=
          mem_biUnion.mpr ⟨e,edge,by simp [ends]⟩
        rw [if_pos he,on_piece z C _ hi,on_piece z C _ hj,sub_self]
      · exact if_neg he
    · funext i
      change readWord (post a (E.image Prod.fst) i) (h.1 i) (t z i) = 0
      by_cases hi : i ∈ E.image Prod.fst
      · simp [post,hi,readWord]
      rw [post, if_neg hi]
      by_cases hv : i ∈ vertices σ E
      · let C : ↥(pieces σ E) := ⟨_,mem_piece hv⟩
        have hiC : i ∈ vertices σ C.val := cluster_mem hv
        rw [on_piece z C _ hiC]
        apply (z C).property.1 i hiC
        intro hC
        obtain ⟨e,he,eq⟩ := mem_image.mp hC
        exact hi (mem_image.mpr ⟨e,(piece_component C.property).sub he,eq⟩)
      · rw [show t z i = 0 from dif_neg hv,map_zero]
    · funext j
      change readWord (post c (E.image Prod.snd) j) (h.2 j) (t z (σ.symm j)) = 0
      by_cases hj : j ∈ E.image Prod.snd
      · simp [post,hj,readWord]
      rw [post, if_neg hj]
      by_cases hv : σ.symm j ∈ vertices σ E
      · let C : ↥(pieces σ E) := ⟨_,mem_piece hv⟩
        have hiC : σ.symm j ∈ vertices σ C.val := cluster_mem hv
        have hjC : j ∈ (vertices σ C.val).image σ :=
          mem_image.mpr ⟨σ.symm j,hiC,σ.apply_symm_apply _⟩
        rw [on_piece z C _ hiC]
        apply (z C).property.2 j hjC
        intro hC
        obtain ⟨e,he,eq⟩ := mem_image.mp hC
        exact hj (mem_image.mpr ⟨e,(piece_component C.property).sub he,eq⟩)
      · rw [show t z (σ.symm j) = 0 from dif_neg hv,map_zero]
  · intro z w eq
    funext C
    have hc := piece_component C.property
    obtain ⟨e,he⟩ := hc.nonempty
    have hi : e.1 ∈ vertices σ C.val := mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
    have values := congrArg Prod.fst (congrFun (congrArg Prod.fst eq) e.1)
    change (if a e.1 = some true then t z e.1 else 0) =
      (if a e.1 = some true then t w e.1 else 0) at values
    simp only [if_pos (full e (hc.sub he)),on_piece z C _ hi,on_piece w C _ hi] at values
    exact Subtype.ext values

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PathPolicyModel -/
section
/-! # The six classes of pivots on paths and broken cycles -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- Classes 0,1,2 use the first port, classes 3,4,5 the second. -/
def secondSide (k : Fin 6) : Bool := decide (3 ≤ k.val)

namespace Trace
variable {σ : Equiv.Perm (Fin n)} {C : Edges n} (L : Trace σ C)

/-- Break a cycle at its last edge. Every vertex of a cycle has both
widths erased, so a broken cycle always uses the first ports. -/
def useSecond (c : Widths n) : Bool :=
  decide (¬ L.closed ∧ c (σ (L.src L.start)) ≠ none)

def rankAt (c : Widths n) (i : Fin C.card) : Option (Fin 6) :=
  if L.closed ∧ i = L.last then none
  else if L.useSecond c then some ⟨3 + i.val % 3, by omega⟩
  else some ⟨(C.card - 1 - i.val) % 3, by omega⟩

def pivotAt (c : Widths n) (i : Fin C.card) : Fin n :=
  if L.useSecond c then σ.symm (L.dst i) else L.src i

def atVertex (c : Widths n) (x : Fin n) : Option (Fin 6) :=
  if h : ∃ i, L.pivotAt c i = x then L.rankAt c h.choose else none

def atTail (c : Widths n) (x : Fin n) : Option (Fin 6) :=
  if h : ∃ i, L.src i = x then L.rankAt c h.choose else none

end Trace

/-- The trace is chosen once as a function of the permutation and
component. The choices outside nonempty short components are unused. -/
def pathPolicy (n : ℕ) : Policy n where
  side := secondSide
  label σ _ c C :=
    if h : Nonempty (Trace σ C) then (Classical.choice h).atVertex c else fun _ => none
  mark σ _ c C :=
    if h : Nonempty (Trace σ C) then (Classical.choice h).atTail c else fun _ => none

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.TraceIndices -/
section
/-! # Indices and adjacent arrows in a trace -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Trace
variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {C : Edges n}
    (L : Trace σ C) (simple : Simple C)
include simple

theorem src_inj : Function.Injective L.src := by
  intro i j eq
  exact L.order.injective (Subtype.ext (simple.tail _ (L.order i).property _ (L.order j).property eq))

theorem dst_inj : Function.Injective L.dst := by
  intro i j eq
  exact L.order.injective (Subtype.ext (simple.head _ (L.order i).property _ (L.order j).property eq))

/-- The sole possible step outside traversal order is the closing step
of a cycle, whose last arrow will have no tag. -/
theorem consecutive (i j : Fin C.card) (adj : L.dst i = σ (L.src j)) :
    j.val = i.val + 1 ∨ (L.closed ∧ i = L.last ∧ j = L.start) := by
  by_cases hi : i.val + 1 < C.card
  · let p : Fin C.card := ⟨i.val + 1,hi⟩
    have next : L.dst i = σ (L.src p) := L.step i p rfl
    have eq := L.src_inj simple (σ.injective (adj.symm.trans next))
    exact Or.inl (congrArg Fin.val eq)
  have last : i = L.last := Fin.ext (by simp only [Trace.last]; omega)
  by_cases hj : 0 < j.val
  · let p : Fin C.card := ⟨j.val - 1,by omega⟩
    have prev : L.dst p = σ (L.src j) := L.step p j (by dsimp [p]; omega)
    have eq := congrArg Fin.val (L.dst_inj simple (adj.trans prev.symm))
    dsimp [p] at eq
    omega
  have first : j = L.start := Fin.ext (by simp only [Trace.start]; omega)
  exact Or.inr ⟨by rw [last,first] at adj; exact adj,last,first⟩

variable (c : Widths n)

theorem pivot_inj : Function.Injective (L.pivotAt c) := by
  cases e : L.useSecond c
  · intro i j he
    simp only [pivotAt,e,Bool.false_eq_true,if_false] at he
    exact L.src_inj simple he
  · intro i j he
    simp only [pivotAt,e,if_true] at he
    exact L.dst_inj simple (σ.symm.injective he)

theorem label_pivot (i : Fin C.card) : L.atVertex c (L.pivotAt c i) = L.rankAt c i := by
  have h : ∃ j, L.pivotAt c j = L.pivotAt c i := ⟨i,rfl⟩
  rw [atVertex,dif_pos h,L.pivot_inj simple c h.choose_spec]

theorem tag_tail (i : Fin C.card) : L.atTail c (L.src i) = L.rankAt c i := by
  have h : ∃ j, L.src j = L.src i := ⟨i,rfl⟩
  rw [atTail,dif_pos h,L.src_inj simple h.choose_spec]

end Trace

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TraceSavingsEnds -/
section
/-! # Interior and exterior ports of an ordered component -/

namespace Noncomputability.Sampling.Pivot.Trace
open Nomination Finset

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {C E : Edges n} (L : Trace σ C)

theorem prior_arrow {i : Fin C.card} (not_start : i ≠ L.start) :
    ∃ j, j.val + 1 = i.val ∧ L.dst j = σ (L.src i) := by
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => not_start (Fin.ext h))
  let j : Fin C.card := ⟨i.val-1,by omega⟩
  have prev : j.val+1 = i.val := Nat.sub_add_cancel pos
  exact ⟨j,prev,L.step j i prev.symm⟩

theorem following_arrow {i : Fin C.card} (not_last : i ≠ L.last) :
    ∃ j, j.val = i.val + 1 ∧ L.dst i = σ (L.src j) := by
  have ne : i.val ≠ C.card-1 := fun h => not_last (Fin.ext h)
  let j : Fin C.card := ⟨i.val+1,by omega⟩
  exact ⟨j,rfl,L.step i j rfl⟩

/-- All vertices occur as sources, apart from the possible terminal
vertex of a path. In a cycle the insertion is redundant. -/
theorem vertex_list :
    vertices σ C = insert (σ.symm (L.dst L.last)) (univ.image L.src) := by
  ext v
  constructor
  · intro h
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp h
    obtain ⟨i,eq⟩ := L.order.surjective ⟨e,he⟩
    have p : (L.order i).val = e := congrArg Subtype.val eq
    rw [← p] at hv
    rcases mem_insert.mp hv with left | right
    · exact mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,left.symm⟩))
    · have head : v = σ.symm (L.dst i) := mem_singleton.mp right
      by_cases last : i = L.last
      · exact mem_insert.mpr (.inl (last ▸ head))
      obtain ⟨j,_,next⟩ := L.following_arrow last
      rw [head,next,σ.symm_apply_apply]
      exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_univ j)))
  · intro h
    rcases mem_insert.mp h with rfl | src
    · exact mem_biUnion.mpr ⟨_,(L.order L.last).property,by simp [ends,dst]⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp src
      exact mem_biUnion.mpr ⟨_,(L.order i).property,by simp [ends,Trace.src]⟩

/-- On an open path the unmatched end of each exterior vertex is not
used by any arrow of the path. -/
theorem exterior_free (simple : Simple C) (path : ¬ L.closed) :
    σ (L.src L.start) ∉ univ.image L.dst ∧
    σ.symm (L.dst L.last) ∉ univ.image L.src := by
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    have step := (L.consecutive simple i L.start eq).resolve_right (fun c => path c.1)
    simp [start] at step
  · intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    have link := σ.symm_apply_eq.mp eq.symm
    have step := (L.consecutive simple L.last i link).resolve_right (fun c => path c.1)
    unfold last at step
    simp only at step
    omega

/-- If every execution is a comparison, the ports exterior to an open
component keep their original widths. Closedness of the component rules
out erasure by an arrow from a different component. -/
theorem exterior_post (a c : Widths n) (simple : Simple C) (hc : Component σ E C)
    (path : ¬ L.closed) :
    post c (E.image Prod.snd) (σ (L.src L.start)) = c (σ (L.src L.start)) ∧
    post a (E.image Prod.fst) (σ.symm (L.dst L.last)) = a (σ.symm (L.dst L.last)) := by
  obtain ⟨first,last⟩ := L.exterior_free simple path
  constructor
  · apply if_neg
    intro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    have incident : L.src L.start ∈ ends σ e := by simp [ends,eq]
    have inner : L.src L.start ∈ vertices σ C := by
      rw [L.vertex_list]
      exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_univ L.start)))
    obtain ⟨i,hi⟩ := L.order.surjective ⟨e,hc.closed e he _ incident inner⟩
    exact first (mem_image.mpr ⟨i,mem_univ _,(congrArg (fun x : ↥C => x.val.2) hi).trans eq⟩)
  · apply if_neg
    intro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    have incident : σ.symm (L.dst L.last) ∈ ends σ e := by simp [ends,eq]
    have inner : σ.symm (L.dst L.last) ∈ vertices σ C := by
      rw [L.vertex_list]
      exact mem_insert_self _ _
    obtain ⟨i,hi⟩ := L.order.surjective ⟨e,hc.closed e he _ incident inner⟩
    exact last (mem_image.mpr ⟨i,mem_univ _,(congrArg (fun x : ↥C => x.val.1) hi).trans eq⟩)

end Noncomputability.Sampling.Pivot.Trace
end

/- Noncomputability.TraceTransferEnds -/
section
/-! # A trace-independent formula for the loss of a component -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {C : Edges n}

namespace Trace
variable (L : Trace σ C)

/-- On the second side, all vertices occur as targets except possibly
the vertex at the start. -/
theorem target_list :
    (vertices σ C).image σ = insert (σ (L.src L.start)) (univ.image L.dst) := by
  ext y
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [L.vertex_list] at hv
    rcases mem_insert.mp hv with rfl | src
    · rw [σ.apply_symm_apply]
      exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_univ _)))
    obtain ⟨i,_,rfl⟩ := mem_image.mp src
    by_cases h : i = L.start
    · rw [h]
      exact mem_insert_self _ _
    obtain ⟨j,_,prev⟩ := L.prior_arrow h
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨j,mem_univ _,prev⟩))
  · intro h
    rcases mem_insert.mp h with rfl | dst
    · apply mem_image_of_mem
      rw [L.vertex_list]
      exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_univ _)))
    obtain ⟨i,_,rfl⟩ := mem_image.mp dst
    exact mem_image.mpr ⟨σ.symm (L.dst i),
      mem_biUnion.mpr ⟨_,(L.order i).property,by simp [ends,Trace.dst]⟩,σ.apply_symm_apply _⟩

private theorem indexed_ports (p : Fin n × Fin n → Fin n) :
    C.image p = univ.image (fun j => p (L.order j).val) := by
  ext i
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj⟩ := L.order.surjective ⟨e,he⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg (fun x : ↥C => p x.val) hj⟩
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (L.order j).property

end Trace

/-- The loss is the product of the unseen fractions on the unused
ports at touched vertices. Both products are empty on a cycle. -/
theorem endpoint_product (sc : Simple C) (ex : Nonempty (Trace σ C)) (a c : Widths n) :
    endpointLoss σ a c C =
      (∏ j ∈ (vertices σ C).image σ \ C.image Prod.snd, (1 - fraction (c j))) *
      (∏ i ∈ vertices σ C \ C.image Prod.fst, (1 - fraction (a i))) := by
  let L := Classical.choice ex
  have hx : C.image Prod.fst = univ.image L.src := L.indexed_ports Prod.fst
  have hy : C.image Prod.snd = univ.image L.dst := L.indexed_ports Prod.snd
  rw [endpointLoss,dif_pos ex,L.target_list,L.vertex_list,hx,hy]
  change (if L.closed then 1 else
    (1 - fraction (c (σ (L.src L.start)))) * (1 - fraction (a (σ.symm (L.dst L.last))))) = _
  by_cases cycle : L.closed
  · have eq : L.dst L.last = σ (L.src L.start) := cycle
    have usedX : σ.symm (L.dst L.last) ∈ univ.image L.src := by
      rw [eq,σ.symm_apply_apply]
      exact mem_image_of_mem _ (mem_univ _)
    have usedY : σ (L.src L.start) ∈ univ.image L.dst := by
      rw [← eq]
      exact mem_image_of_mem _ (mem_univ _)
    simp only [if_pos cycle,insert_eq_of_mem usedX,insert_eq_of_mem usedY,
      Finset.sdiff_self,prod_empty,mul_one]
  · obtain ⟨freeY,freeX⟩ := L.exterior_free sc cycle
    simp only [if_neg cycle,insert_sdiff_cancel freeX,insert_sdiff_cancel freeY,prod_singleton]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.FreeCount -/
section
/-! # Free shifts of one path or cycle -/

namespace Noncomputability.Sampling.Pivot
open Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 2600000

variable {b n : ℕ}

private theorem endpoint_reading (a : Widths n) (h : Fin n → Hash b) (I : Masks n)
    (i : Fin n) (x : Word b) :
    (∀ j ∈ insert i I, j ∉ I → readWord (a j) (h j) x = 0) ↔
      readWord (post a I i) (h i) x = 0 := by
  by_cases hi : i ∈ I
  · simp [insert_eq_of_mem hi, post, hi, readWord]
    exact fun j hj hn => (hn hj).elim
  · simp [post, hi]
    exact fun _ j hj hn => (hn hj).elim

private theorem endpoint_fraction (a : Widths n) (I : Masks n) (i : Fin n) :
    (∏ j ∈ insert i I \ I, (1 - fraction (a j))) = 1 - fraction (post a I i) := by
  by_cases hi : i ∈ I
  · simp [insert_eq_of_mem hi, post, hi, fraction]
  · rw [insert_sdiff_cancel hi, prod_singleton, post, if_neg hi]

/-- Only the last source-side port and the first target-side port can
constrain a common shift. On a cycle both of them have been erased. -/
theorem free_count {b n : ℕ} (even : 2 ∣ b) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (binary : ∀ j, c j ≠ some false) (h : Tables b n) (C : Edges n) (sc : Simple C)
    (ex : Nonempty (Trace σ C)) :
    QIT.log2 (Fintype.card (FreeShift σ a c h C)) = b * endpointLoss σ a c C := by
  obtain ⟨L⟩ := ex
  have ports (p : Fin n × Fin n → Fin n) :
      C.image p = univ.image (fun j => p (L.order j).val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      obtain ⟨j,hj⟩ := L.order.surjective ⟨e,he⟩
      exact mem_image.mpr ⟨j,mem_univ _,congrArg (fun x : ↥C => p x.val) hj⟩
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem _ (L.order j).property
  let i := σ.symm (L.dst L.last)
  let j := σ (L.src L.start)
  have left : vertices σ C = insert i (C.image Prod.fst) := by
    rw [L.vertex_list,ports Prod.fst]
    rfl
  have right : (vertices σ C).image σ = insert j (C.image Prod.snd) := by
    rw [L.target_list,ports Prod.snd]
    rfl
  let e : FreeShift σ a c h C ≃
      Invisible (post a (C.image Prod.fst) i) (post c (C.image Prod.snd) j) (h.1 i) (h.2 j) :=
    Equiv.subtypeEquivRight fun x => by
      rw [right,left,endpoint_reading,endpoint_reading]
  have bin : post c (C.image Prod.snd) j ≠ some false := by
    unfold post
    split
    · simp
    · exact binary _
  rw [Fintype.card_congr e, invisible_count even _ _ bin, endpoint_product sc ⟨L⟩,
    right,left,endpoint_fraction,endpoint_fraction,mul_assoc]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TraceCredit -/
section
/-! # Exact credit on a trace of comparison arrows -/

namespace Noncomputability.Sampling.Pivot.Trace
open Nomination Finset
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {C : Edges n}
    (L : Trace σ C) (a c : Widths n)

private theorem first_rank (j : ℕ) :
    secondSide ⟨j % 3, by omega⟩ = false := by
  simp only [secondSide, decide_eq_false_iff_not]
  omega

private theorem second_rank (j : ℕ) :
    secondSide ⟨3 + j % 3, by omega⟩ = true := by
  simp only [secondSide, decide_eq_true_eq]
  omega

/-- When we use first ports, each partner is erased. At the start
this follows either from closing the cycle or from the choice of side. -/
private theorem first_partner (zero : ∀ i, c (L.dst i) = none)
    (side : L.useSecond c = false) (i : Fin C.card) : c (σ (L.src i)) = none := by
  by_cases h : i = L.start
  · subst i
    by_cases closed : L.closed
    · exact closed ▸ zero L.last
    · simpa [useSecond,closed] using side
  · have prev : 0 < i.val := Nat.pos_of_ne_zero (fun hi => h (Fin.ext hi))
    let j : Fin C.card := ⟨i.val-1,by omega⟩
    have link : L.dst j = σ (L.src i) := L.step j i (by unfold j; simp; omega)
    rw [← link, zero]

/-- When we use second ports, only the last partner may survive.
The initial partner is then a full word by the binary assumption. -/
private theorem second_partner (binary : ∀ j, c j ≠ some false)
    (zero : ∀ i, a (L.src i) = none) (side : L.useSecond c = true) (i : Fin C.card) :
    fraction (a (σ.symm (L.dst i))) = if i = L.last then L.penalty a c else 0 := by
  by_cases h : i = L.last
  · subst i
    obtain ⟨open_path,seen⟩ := of_decide_eq_true side
    have full : c (σ (L.src L.start)) = some true := by
      rcases e : c (σ (L.src L.start)) with _ | ⟨_|_⟩
      · exact (seen e).elim
      · exact (binary _ e).elim
      · rfl
    simp [penalty,open_path,full,fraction]
  · have next : i.val+1 < C.card := by
      have ne : i.val ≠ C.card-1 := fun hi => h (Fin.ext hi)
      omega
    let j : Fin C.card := ⟨i.val+1,next⟩
    have link : L.dst i = σ (L.src j) := L.step i j rfl
    rw [if_neg h, link, σ.symm_apply_apply, zero]
    rfl

private theorem single_credit (binary : ∀ j, c j ≠ some false)
    (zero : ∀ i, a (L.src i) = none ∧ c (L.dst i) = none)
    (tag : Ranks n 6) (tags : ∀ i, tag (L.src i) = L.rankAt c i) (i : Fin C.card) :
    credit secondSide σ a c tag (L.order i).val =
      1 - (if i = L.last then L.penalty a c else 0) := by
  change credit secondSide σ a c tag (L.src i,L.dst i) = _
  by_cases skip : L.closed ∧ i = L.last
  · simp [credit,tags,rankAt,skip.1,skip.2,penalty]
  cases side : L.useSecond c with
  | true =>
    have width := L.second_partner a c binary (fun j => (zero j).1) side i
    simp [credit,tags,rankAt,skip,side,second_rank,width]
  | false =>
    have erased := L.first_partner c (fun j => (zero j).2) side
    have no_loss : (if i = L.last then L.penalty a c else 0) = 0 := by
      split
      · next last =>
        have open_path : ¬ L.closed := fun h => skip ⟨h,last⟩
        simp [penalty,open_path,erased,fraction]
      · rfl
    rw [no_loss]
    simp [credit,tags,rankAt,skip,side,first_rank,erased,fraction]

/-- Once the tags agree with the trace, the credit calculation itself
uses only their chosen side and does not require a length bound. -/
theorem total_credit_of_tags (binary : ∀ j, c j ≠ some false)
    (zero : ∀ i, a (L.src i) = none ∧ c (L.dst i) = none)
    (tag : Ranks n 6) (tags : ∀ i, tag (L.src i) = L.rankAt c i) :
    (∑ e ∈ C, credit secondSide σ a c tag e) = (C.card : ℝ) - L.penalty a c := by
  rw [← sum_coe_sort C, ← L.order.sum_comp]
  simp only [L.single_credit a c binary zero tag tags, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, if_true]

/-- A short component contributes one symbol per edge, less its cycle
or endpoint loss. -/
theorem total_credit (_small : C.card ≤ 3) (binary : ∀ j, c j ≠ some false)
    (zero : ∀ i, a (L.src i) = none ∧ c (L.dst i) = none)
    (tag : Ranks n 6) (tags : ∀ i, tag (L.src i) = L.rankAt c i) :
    (∑ e ∈ C, credit secondSide σ a c tag e) = (C.card : ℝ) - L.penalty a c :=
  L.total_credit_of_tags a c binary zero tag tags

end Noncomputability.Sampling.Pivot.Trace
end


