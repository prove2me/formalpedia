-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paD_mono
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:05:08.720336+00:00
-- url     : https://prove2.me/submissions/ff341aee-2f76-486d-a774-44d50423ae67

import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical

lemma pdm : ∀ (n : ℕ) (m : Fin n → ι) (β : ι →₀ ℕ) (a : ℂ),
    MvPolynomial.constantCoeff (paPD n m (MvPolynomial.monomial β a)) =
      if Finsupp.toMultiset β = (List.ofFn m : Multiset ι) then a * paFact β else 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro m β a
    simp only [paPD, List.ofFn_zero, Multiset.coe_nil, MvPolynomial.constantCoeff_monomial]
    by_cases h : β = 0
    · subst h; simp [paFact]
    · rw [if_neg h, if_neg]
      intro h2
      apply h
      exact (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) (by rw [h2, map_zero])
  | succ n ih =>
    intro m β a
    simp only [paPD, MvPolynomial.pderiv_monomial]
    rw [ih]
    set i := m (Fin.last n) with hi
    have hof : (List.ofFn m : Multiset ι) = (List.ofFn (Fin.init m) : Multiset ι) + {i} := by
      rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add]; rfl
    by_cases h0 : β i = 0
    · rw [if_neg (c := Finsupp.toMultiset β = _)]
      · simp [h0]
      · intro h
        have : i ∈ Finsupp.toMultiset β := by rw [h, hof]; simp
        rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at this
        exact this h0
    · have hb : β = (β - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      have htm : Finsupp.toMultiset β = Finsupp.toMultiset (β - Finsupp.single i 1) + {i} := by
        conv_lhs => rw [hb]
        rw [map_add, Finsupp.toMultiset_single, one_smul]
      have hiff : (Finsupp.toMultiset β = (List.ofFn m : Multiset ι)) ↔ Finsupp.toMultiset (β - Finsupp.single i 1) = (List.ofFn (Fin.init m) : Multiset ι) := by
        rw [htm, hof]; exact add_left_inj _
      have hf : paFact β = β i * paFact (β - Finsupp.single i 1) := by
        unfold paFact
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => ((β - Finsupp.single i 1 : ι →₀ ℕ) j).factorial) (Finset.mem_univ i), ← mul_assoc]
        congr 1
        · have : (β - Finsupp.single i 1 : ι →₀ ℕ) i = β i - 1 := by simp
          rw [this]; exact (Nat.mul_factorial_pred h0).symm
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_erase.mp hj).1
          simp [hj']
      by_cases h : Finsupp.toMultiset β = (List.ofFn m : Multiset ι)
      · rw [if_pos h, if_pos (hiff.mp h), hf]; push_cast; ring
      · rw [if_neg h, if_neg (mt hiff.mpr h)]

lemma pfd (p : MvPolynomial ι ℂ) (y : EuclideanSpace ℂ ι) :
    HasFDerivAt (paPF p) (∑ i, paPF (MvPolynomial.pderiv i p) y • (EuclideanSpace.proj (𝕜 := ℂ) i)) y := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : paPF (MvPolynomial.C a : MvPolynomial ι ℂ) = fun _ => a := by funext v; simp [paPF]
    rw [this]
    refine (hasFDerivAt_const a y).congr_fderiv ?_
    symm; exact Finset.sum_eq_zero fun i _ => by simp [paPF]
  | add p q hp hq =>
    have : paPF (p+q) = fun v => paPF p v + paPF q v := by funext v; simp [paPF]
    rw [this]
    refine (hp.add hq).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul]; simp [paPF]
  | mul_X p j hp =>
    have : paPF (p * MvPolynomial.X j) = fun v => paPF p v * (EuclideanSpace.proj (𝕜 := ℂ) j) v := by
      funext v; simp [paPF]
    rw [this]
    refine (hp.mul (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt).congr_fderiv ?_
    have h2 : ∀ i, paPF (MvPolynomial.pderiv i (p * MvPolynomial.X j)) y =
        paPF (MvPolynomial.pderiv i p) y * (EuclideanSpace.proj (𝕜 := ℂ) j) y + (if i = j then paPF p y else 0) := by
      intro i
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases h : i = j
      · subst h; simp [paPF]
      · rw [Pi.single_eq_of_ne (Ne.symm h)]; simp [paPF, h]
    simp only [h2, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_comm, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

lemma pfc (p : MvPolynomial ι ℂ) (k : WithTop ℕ∞) : ContDiff ℂ k (paPF p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : paPF (MvPolynomial.C a : MvPolynomial ι ℂ) = fun _ => a := by funext v; simp [paPF]
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : paPF (p+q) = fun v => paPF p v + paPF q v := by funext v; simp [paPF]
    rw [this]; exact hp.add hq
  | mul_X p j hp =>
    have : paPF (p * MvPolynomial.X j) = fun v => paPF p v * (EuclideanSpace.proj (𝕜 := ℂ) j) v := by
      funext v; simp [paPF]
    rw [this]; exact hp.mul (EuclideanSpace.proj (𝕜 := ℂ) j).contDiff

lemma pfi [DecidableEq ι] : ∀ (n : ℕ) (m : Fin n → ι) (p : MvPolynomial ι ℂ) (x : EuclideanSpace ℂ ι),
    iteratedFDeriv ℂ n (paPF p) x (fun k => EuclideanSpace.single (m k) (1:ℂ)) = paPF (paPD n m p) x := by
  intro n
  induction n with
  | zero => intro m p x; simp [paPD]
  | succ n ih =>
    intro m p x
    rw [iteratedFDeriv_succ_apply_right]
    set v : EuclideanSpace ℂ ι := EuclideanSpace.single (m (Fin.last n)) (1:ℂ) with hv
    have hcd : ContDiff ℂ (⊤ : ℕ∞) (fun y => fderiv ℂ (paPF p) y) := (pfc p ⊤).fderiv_right (by simp)
    have h1 := (ContinuousLinearMap.apply ℂ ℂ v).iteratedFDeriv_comp_left (i := n) hcd.contDiffAt (x := x) (by exact_mod_cast le_top)
    have h2 : (ContinuousLinearMap.apply ℂ ℂ v) ∘ (fun y => fderiv ℂ (paPF p) y) = paPF (MvPolynomial.pderiv (m (Fin.last n)) p) := by
      funext y
      simp only [Function.comp, ContinuousLinearMap.apply_apply]
      rw [(pfd p y).fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (m (Fin.last n))]
      · simp [hv]
      · intro j _ hj; simp [hv, hj]
      · simp
    rw [h2] at h1
    have h3 := ih (Fin.init m) (MvPolynomial.pderiv (m (Fin.last n)) p) x
    rw [h1] at h3
    exact h3

lemma pdpf (α : ι →₀ ℕ) (p : MvPolynomial ι ℂ) : paD α (paPF p) = MvPolynomial.constantCoeff
    (paPD _ (fun k => (Finsupp.toMultiset α).toList.get (k.cast (Multiset.length_toList _).symm)) p) := by
  classical
  unfold paD polyDeriv
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
  rw [pfi]
  simp only [paPF]
  have : (fun i => (0 : EuclideanSpace ℂ ι) i) = 0 := by funext i; simp
  rw [this, MvPolynomial.eval_zero]

lemma ofFn_cast (l : List ι) (N : ℕ) (h : N = l.length) : List.ofFn (fun k : Fin N => l.get (k.cast h)) = l := by
  subst h; simp

lemma pdmono [DecidableEq ι] (α β : ι →₀ ℕ) : paD α (paMono β) = if α = β then (paFact α : ℂ) else 0 := by
  unfold paMono
  rw [pdpf, pdm, ofFn_cast, Multiset.coe_toList, one_mul]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h, if_neg]
    exact fun h2 => h ((Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) h2).symm

lemma paD_sum (α : ι →₀ ℕ) {κ : Type} (s : Finset κ) (c : κ → ℂ) (p : κ → MvPolynomial ι ℂ) :
    paD α (∑ b ∈ s, c b • paPF (p b)) = ∑ b ∈ s, c b * paD α (paPF (p b)) := by
  unfold paD polyDeriv
  have hf : (∑ b ∈ s, c b • paPF (p b)) = fun y => ∑ b ∈ s, c b • paPF (p b) y := by
    funext y; simp [Finset.sum_apply]
  rw [hf]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun b _ => ((pfc (p b) _).const_smul (c b)).contDiffAt)]
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (fun y => c b • paPF (p b) y) = c b • paPF (p b) from rfl, iteratedFDeriv_const_smul_apply (pfc (p b) _).contDiffAt]
  simp [mul_left_comm]

lemma pjm (c : ℕ) (m : ι →₀ ℕ) : paJet c (paMono m) = if m ∈ paS c then paMono m else 0 := by
  classical
  unfold paJet
  simp only [pdmono]
  have : ∀ α ∈ paS (ι := ι) c, ((if α = m then (paFact α : ℂ) else 0) / (paFact α : ℂ)) • paMono α = if α = m then paMono m else 0 := by
    intro α _
    by_cases h : α = m
    · subst h
      have : (paFact α : ℂ) ≠ 0 := by
        unfold paFact; exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
      simp [this]
    · simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']

lemma pjet (c : ℕ) (H : EuclideanSpace ℂ ι → ℂ) {α : ι →₀ ℕ} (hα : α ∈ paS c) : paD α (paJet c H) = paD α H := by
  classical
  unfold paJet
  have h := paD_sum α (paS c) (fun b => paD b H / paFact b) (fun b => MvPolynomial.monomial b 1)
  simp only [← paMono.eq_def] at h
  rw [h]
  simp only [pdmono, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hα]
  have : (paFact α : ℂ) ≠ 0 := by
    unfold paFact; exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  field_simp

theorem _root_.solution (α β : ι →₀ ℕ) : paD α (paMono β) = if α = β then (paFact α : ℂ) else 0  := by
  classical
  exact pdmono α β
