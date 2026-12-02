-- Prove2me | solution 1 for NegativeDP.Stationary.theorem51g
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:16.874524+00:00
-- url     : https://prove2.me/submissions/fc8d29e9-1699-497e-816e-717956b121d3

import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan MarkovPlan.toPlan stationary)

namespace NegativeDP.Stationary.R9NDPFinite

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Append `(a, t)` to a history (the map used in `historyLaw`). -/
def snoc {n : ℕ} (h : Hist S A n) (a : A) (t : S) : Hist S A (n + 1) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A) (Fin.last n)).symm
    ((h.2, a), h.1), t)

/-- Prepend the pair `(s, a)` to a history. -/
def consH (s : S) (a : A) {k : ℕ} (h : Hist S A k) : Hist S A (k + 1) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => S × A) 0).symm
    ((s, a), h.1), h.2)

/-- The empty history at state `s`. -/
def start (s : S) : Hist S A 0 := ((fun i : Fin 0 => Fin.elim0 i), s)

lemma measurable_snoc (n : ℕ) :
    Measurable (fun x : (Hist S A n × A) × S => snoc x.1.1 x.1.2 x.2) := by
  unfold snoc; fun_prop

lemma measurable_consH (s : S) (a : A) (k : ℕ) :
    Measurable (fun h : Hist S A k => consH s a h) := by
  unfold consH; fun_prop

lemma measurable_start : Measurable (fun s : S => (start s : Hist S A 0)) := by
  unfold start; fun_prop

lemma snoc_eq {n : ℕ} (h : Hist S A n) (a : A) (t : S) :
    snoc h a t = (Fin.snoc (α := fun _ => S × A) h.1 (h.2, a), t) := by
  show (Fin.insertNth (α := fun _ => S × A) (Fin.last n) (h.2, a) h.1, t) = _
  rw [Fin.insertNth_last']

lemma consH_eq (s : S) (a : A) {k : ℕ} (h : Hist S A k) :
    consH s a h = (Fin.cons (α := fun _ => S × A) (s, a) h.1, h.2) := by
  show (Fin.insertNth (α := fun _ => S × A) 0 (s, a) h.1, h.2) = _
  rw [Fin.insertNth_zero']

lemma snoc_consH (s : S) (a : A) {k : ℕ} (h : Hist S A k) (b : A) (t : S) :
    snoc (consH s a h) b t = consH s a (snoc h b t) := by
  rw [snoc_eq, consH_eq, consH_eq, snoc_eq]
  simp only [Fin.cons_snoc_eq_snoc_cons]
  rfl

lemma consH_start (s : S) (a : A) (t : S) :
    consH s a (start t : Hist S A 0) = snoc (start s) a t := by
  rw [snoc_eq, consH_eq]
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i
  rfl

lemma historyLaw_succ (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
    historyLaw P π s (n + 1) = (stageLaw P π s n).map (fun x => snoc x.1.1 x.1.2 x.2) := rfl

lemma historyLaw_zero (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) :
    historyLaw P π s 0 = Measure.dirac (start s) := rfl

lemma isProb_historyLaw (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) :
    ∀ n, IsProbabilityMeasure (historyLaw P π s n)
  | 0 => by rw [historyLaw_zero]; infer_instance
  | n + 1 => by
    haveI := isProb_historyLaw P π s n
    haveI := π.κ_markov n
    haveI := P.q_markov
    haveI : IsMarkovKernel (nextKernel P n) := by unfold nextKernel; infer_instance
    haveI : IsProbabilityMeasure (stageLaw P π s n) := by
      show IsProbabilityMeasure ((historyLaw P π s n ⊗ₘ π.κ n) ⊗ₘ nextKernel P n)
      infer_instance
    rw [historyLaw_succ]
    exact Measure.isProbabilityMeasure_map (measurable_snoc n).aemeasurable

lemma lintegral_stageLaw (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ)
    (G : (Hist S A n × A) × S → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G x ∂stageLaw P π s n =
      ∫⁻ h, ∫⁻ a, ∫⁻ t, G ((h, a), t) ∂P.q (h.2, a) ∂π.κ n h ∂historyLaw P π s n := by
  haveI := π.κ_markov n
  haveI := P.q_markov
  haveI : IsMarkovKernel (nextKernel P n) := by unfold nextKernel; infer_instance
  haveI := isProb_historyLaw P π s n
  have hnk : ∀ ha : Hist S A n × A, nextKernel P n ha = P.q (ha.1.2, ha.2) := fun ha => by
    simp [nextKernel, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
  show ∫⁻ x, G x ∂((historyLaw P π s n ⊗ₘ π.κ n) ⊗ₘ nextKernel P n) = _
  rw [Measure.lintegral_compProd hG,
    Measure.lintegral_compProd (f := fun ha => ∫⁻ t, G (ha, t) ∂nextKernel P n ha)
      hG.lintegral_kernel_prod_right']
  simp only [hnk]

lemma lintegral_historyLaw_succ (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S)
    (n : ℕ) (g : Hist S A (n + 1) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ h', g h' ∂historyLaw P π s (n + 1) =
      ∫⁻ h, ∫⁻ a, ∫⁻ t, g (snoc h a t) ∂P.q (h.2, a) ∂π.κ n h ∂historyLaw P π s n := by
  rw [historyLaw_succ, lintegral_map hg (measurable_snoc n)]
  exact lintegral_stageLaw P π s n _ (hg.comp (measurable_snoc n))

lemma measurable_loss (P : Problem S A) :
    Measurable (fun x : S × A × S => ENNReal.ofReal (-P.r x)) :=
  ENNReal.measurable_ofReal.comp P.r_measurable.neg

lemma stageLoss_eq (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
    stageLoss P π s n = ∫⁻ h, ∫⁻ a, ∫⁻ t, ENNReal.ofReal (-P.r (h.2, a, t))
      ∂P.q (h.2, a) ∂π.κ n h ∂historyLaw P π s n :=
  lintegral_stageLaw P π s n (fun x => ENNReal.ofReal (-P.r (x.1.1.2, x.1.2, x.2)))
    ((measurable_loss P).comp (by fun_prop))

lemma meas_inner (P : Problem S A) {n : ℕ} (X : (Hist S A n × A) × S → ℝ≥0∞)
    (hX : Measurable X) :
    Measurable (fun ha : Hist S A n × A => ∫⁻ t, X (ha, t) ∂P.q (ha.1.2, ha.2)) := by
  haveI := P.q_markov
  have hm : Measurable (fun ha : Hist S A n × A => (ha.1.2, ha.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  haveI : IsMarkovKernel (P.q.comap _ hm) := Kernel.IsMarkovKernel.comap _ hm
  exact hX.lintegral_kernel_prod_right' (κ := P.q.comap _ hm)

lemma triple_add (P : Problem S A) (π : Plan (S := S) (A := A)) {n : ℕ}
    (μ : Measure (Hist S A n)) (X Y : (Hist S A n × A) × S → ℝ≥0∞) (hX : Measurable X) :
    ∫⁻ h, ∫⁻ a, ∫⁻ t, X ((h, a), t) + Y ((h, a), t) ∂P.q (h.2, a) ∂π.κ n h ∂μ =
      (∫⁻ h, ∫⁻ a, ∫⁻ t, X ((h, a), t) ∂P.q (h.2, a) ∂π.κ n h ∂μ) +
      ∫⁻ h, ∫⁻ a, ∫⁻ t, Y ((h, a), t) ∂P.q (h.2, a) ∂π.κ n h ∂μ := by
  haveI := P.q_markov
  haveI := π.κ_markov n
  have h1 := meas_inner P X hX
  have h2 : Measurable (fun h => ∫⁻ a, ∫⁻ t, X ((h, a), t) ∂P.q (h.2, a) ∂π.κ n h) :=
    h1.lintegral_kernel_prod_right'
  have e3 : ∀ h a, ∫⁻ t, X ((h, a), t) + Y ((h, a), t) ∂P.q (h.2, a) =
      ∫⁻ t, X ((h, a), t) ∂P.q (h.2, a) + ∫⁻ t, Y ((h, a), t) ∂P.q (h.2, a) := fun h a =>
    lintegral_add_left (f := fun t => X ((h, a), t)) (hX.comp (by fun_prop)) _
  have e2 : ∀ h, ∫⁻ a, (∫⁻ t, X ((h, a), t) ∂P.q (h.2, a) + ∫⁻ t, Y ((h, a), t) ∂P.q (h.2, a))
      ∂π.κ n h = ∫⁻ a, ∫⁻ t, X ((h, a), t) ∂P.q (h.2, a) ∂π.κ n h +
        ∫⁻ a, ∫⁻ t, Y ((h, a), t) ∂P.q (h.2, a) ∂π.κ n h := fun h =>
    lintegral_add_left (f := fun a => ∫⁻ t, X ((h, a), t) ∂P.q (h.2, a))
      (h1.comp (measurable_const.prodMk measurable_id)) _
  simp_rw [e3, e2]
  exact lintegral_add_left h2 _

/-- Terminal-value finite-horizon loss. -/
noncomputable def Vt (P : Problem S A) (π : Plan (S := S) (A := A)) (v : S → EReal) :
    (N : ℕ) → (n : ℕ) → Hist S A n → ℝ≥0∞
  | 0, _, h => (-v h.2).toENNReal
  | N + 1, n, h => ∫⁻ a, ∫⁻ t, ENNReal.ofReal (-P.r (h.2, a, t)) +
      Vt P π v N (n + 1) (snoc h a t) ∂P.q (h.2, a) ∂π.κ n h

lemma measurable_Vt (P : Problem S A) (π : Plan (S := S) (A := A)) (v : S → EReal)
    (hv : IsNegM v) : ∀ N n, Measurable (Vt P π v N n)
  | 0, n => EReal.continuous_toENNReal.measurable.comp (hv.1.comp measurable_snd).neg
  | N + 1, n => by
    haveI := π.κ_markov n
    have hX : Measurable (fun x : (Hist S A n × A) × S =>
        ENNReal.ofReal (-P.r (x.1.1.2, x.1.2, x.2)) + Vt P π v N (n + 1) (snoc x.1.1 x.1.2 x.2)) :=
      ((measurable_loss P).comp (by fun_prop)).add
        ((measurable_Vt P π v hv N (n + 1)).comp (measurable_snoc n))
    exact (meas_inner P _ hX).lintegral_kernel_prod_right'

lemma Vt_sum (P : Problem S A) (π : Plan (S := S) (A := A)) (v : S → EReal)
    (hv : IsNegM v) (s : S) : ∀ N n,
    ∫⁻ h, Vt P π v N n h ∂historyLaw P π s n =
      (∑ j ∈ Finset.range N, stageLoss P π s (n + j)) +
      ∫⁻ h, (-v h.2).toENNReal ∂historyLaw P π s (n + N)
  | 0, n => by simp [Vt]
  | N + 1, n => by
    have hX : Measurable (fun x : (Hist S A n × A) × S =>
        ENNReal.ofReal (-P.r (x.1.1.2, x.1.2, x.2))) := (measurable_loss P).comp (by fun_prop)
    simp only [Vt]
    rw [triple_add P π _ (fun x => ENNReal.ofReal (-P.r (x.1.1.2, x.1.2, x.2)))
      (fun x => Vt P π v N (n + 1) (snoc x.1.1 x.1.2 x.2)) hX,
      ← stageLoss_eq, ← lintegral_historyLaw_succ P π s n _ (measurable_Vt P π v hv N (n + 1)),
      Vt_sum P π v hv s N (n + 1)]
    have hsum : (∑ j ∈ Finset.range N, stageLoss P π s (n + 1 + j)) =
        ∑ j ∈ Finset.range N, stageLoss P π s (n + (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [hsum, show n + 1 + N = n + (N + 1) by omega, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    ac_rfl

lemma In_eq_Vt (P : Problem S A) (π : Plan (S := S) (A := A)) (v : S → EReal)
    (hv : IsNegM v) (N : ℕ) (s : S) :
    In P π N v s = -(Vt P π v N 0 (start s) : EReal) := by
  have h := Vt_sum P π v hv s N 0
  rw [historyLaw_zero, lintegral_dirac' _ (measurable_Vt P π v hv N 0)] at h
  let terminal : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ h, (-v h.2).toENNReal ∂historyLaw P π s k
  change Vt P π v N 0 (start s) =
    (∑ j ∈ Finset.range N, stageLoss P π s (0 + j)) + terminal (0 + N) at h
  simp only [Nat.zero_add] at h
  exact congrArg (fun z : ℝ≥0∞ => -(z : EReal)) h.symm

noncomputable def F (P : Problem S A) (m : MarkovPlan S A) (v : S → EReal) :
    ℕ → ℕ → S → EReal
  | 0, _ => v
  | N + 1, n => T P (m n) (F P m v N (n + 1))

lemma Vt_markov (P : Problem S A) (m : MarkovPlan S A) (v : S → EReal)
    (hv : IsNegM v) : ∀ N n (h : Hist S A n),
      -(Vt P m.toPlan v N n h : EReal) = F P m v N n h.2
  | 0, n, h => by
    have hn : 0 ≤ -v h.2 := by
      simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr (hv.2 h.2)
    simp only [Vt, F, EReal.coe_toENNReal hn, neg_neg]
  | N + 1, n, h => by
    have hX : Measurable (fun x : (Hist S A n × A) × S =>
        ENNReal.ofReal (-P.r (x.1.1.2, x.1.2, x.2)) +
        Vt P m.toPlan v N (n + 1) (snoc x.1.1 x.1.2 x.2)) :=
      ((measurable_loss P).comp (by fun_prop)).add
        ((measurable_Vt P m.toPlan v hv N (n + 1)).comp (measurable_snoc n))
    have hm : Measurable (fun a => ∫⁻ t, ENNReal.ofReal (-P.r (h.2, a, t)) +
        Vt P m.toPlan v N (n + 1) (snoc h a t) ∂P.q (h.2, a)) :=
      (meas_inner P _ hX).comp measurable_prodMk_left
    have hdirac : (m.toPlan).κ n h = Measure.dirac ((m n).1 h.2) := rfl
    simp only [Vt, hdirac, lintegral_dirac' _ hm, F, T]
    apply congrArg (fun z : ℝ≥0∞ => -(z : EReal))
    apply lintegral_congr
    intro t
    congr 1
    have hh := Vt_markov P m v hv N (n + 1) (snoc h ((m n).1 h.2) t)
    change -(Vt P m.toPlan v N (n + 1) (snoc h ((m n).1 h.2) t) : EReal) =
      F P m v N (n + 1) t at hh
    rw [← hh, neg_neg, EReal.toENNReal_coe]

lemma fold_F (P : Problem S A) (m : MarkovPlan S A) (v : S → EReal) : ∀ N n,
    (List.range' n N).foldr (fun k w => T P (m k) w) v = F P m v N n
  | 0, n => rfl
  | N + 1, n => by
    simp only [List.range'_succ, List.foldr_cons, F, fold_F P m v N (n + 1)]

end NegativeDP.Stationary.R9NDPFinite

open NegativeDP.Stationary

theorem solution {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] (P : Problem S A) (m : MarkovPlan S A) (n : ℕ) (v : S → EReal)
    (hv : IsNegM v) :
    In P (MarkovPlan.toPlan m) n v = (List.range n).foldr (fun k w => T P (m k) w) v := by
  funext s
  rw [R9NDPFinite.In_eq_Vt P m.toPlan v hv n s, R9NDPFinite.Vt_markov P m v hv n 0]
  have hf := congrFun (R9NDPFinite.fold_F P m v n 0) s
  simpa only [List.range_eq_range', R9NDPFinite.start] using hf.symm
