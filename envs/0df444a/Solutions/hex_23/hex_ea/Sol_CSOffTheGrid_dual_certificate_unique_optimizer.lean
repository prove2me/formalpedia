-- Prove2me | solution 1 for CSOffTheGrid.dual_certificate_unique_optimizer
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:40:49.536614+00:00
-- url     : https://prove2.me/submissions/050588be-986f-46f3-8866-d819a311c3f4

import Mathlib
import Definitions.hex_aa.hex_5a.Def_CSOffTheGrid_Basic

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace CSOffTheGrid

theorem _root_.solution (J : Finset ℤ)
    (hJ : (∃ n : ℕ, 0 < n ∧ J = stdJ n) ∨ (∃ M : ℕ, 0 < M ∧ J = symJ M))
    (T : Finset ℤ) (hT : T ⊆ J) {s : ℕ} (f : Fin s → ℝ) (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ∀ k j, k ≠ j → wrapDist (f k) (f j) ≠ 0) (c : Fin s → ℂ) (hc : ∀ k, c k ≠ 0)
    (hinj : ∀ w : Fin s → ℂ,
      (∀ j : J, (j : ℤ) ∈ T → ∑ k, w k * atom J (f k) 0 j = 0) → w = 0)
    (q : J → ℂ) (hq : IsDualCertificate J T f c q) :
    IsUniqueOptimizer J T (signal J f c) := by
  classical
  have dualPoly_inner_atom (J : Finset ℤ) (q : J → ℂ) (f φ : ℝ) :
      (∑ j : J, star (atom J f φ j) * q j) =
        Complex.exp (-(Complex.I * (φ : ℂ))) * dualPoly J q f := by
    simp only [atom, dualPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have h1 :
        -(Complex.I * ((2 * Real.pi * f * (j : ℝ) + φ : ℝ) : ℂ)) =
          -(Complex.I * (φ : ℂ)) +
            -(((2 * Real.pi * f * (j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add]
    ring
  have hagree (x : J → ℂ) (hx : ∀ j : J, (j : ℤ) ∈ T → x j = signal J f c j) :
      dualObjective J T x q = dualObjective J T (signal J f c) q := by
    unfold dualObjective
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rw [hx j h]
    · rfl
  have hwrap (g b : ℝ) (hw : wrapDist g b = 0) :
      dualPoly J q g = dualPoly J q b := by
    have hdiff := sub_eq_zero.mp (abs_eq_zero.mp hw)
    let n := round (g-b)
    have hg : g = b + (n : ℝ) := by dsimp [n]; linarith
    unfold dualPoly
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [hg]
    have hsplit : -(↑(2 * Real.pi * (b + (n : ℝ)) * (j : ℝ)) * Complex.I) =
        -(↑(2 * Real.pi * b * (j : ℝ)) * Complex.I) +
        (((-n * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hbound (g : ℝ) : ‖dualPoly J q g‖ ≤ 1 := by
    by_cases h : ∀ k, wrapDist g (f k) ≠ 0
    · exact (hq.2.2 g h).le
    push_neg at h
    obtain ⟨k, hk⟩ := h
    rw [hwrap g _ hk, hq.2.1 k]
    simp [csign, norm_div, norm_ne_zero_iff.mpr (hc k)]
  let Rep (x : J → ℂ) (r : ℕ) (t : ℝ) := ∃ a g θ : Fin r → ℝ,
    (∀ i, 0 ≤ a i) ∧ (∀ i, g i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
    x = ∑ i, (a i : ℂ) • atom J (g i) (θ i) ∧ t = ∑ i, a i
  have hpolar (z : ℂ) : ∃ φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (‖z‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) = z := by
    have hp := Real.pi_pos
    have harg := Complex.arg_le_pi z
    have hnarg := Complex.neg_pi_lt_arg z
    by_cases ha : 0 ≤ z.arg
    · exact ⟨z.arg, ⟨ha, by linarith⟩, by
        rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z⟩
    · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      push_cast
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * _),
        Complex.exp_two_pi_mul_I, mul_one, mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I z
  have phase (g θ : ℝ) : atom J g θ = Complex.exp (Complex.I * (θ : ℂ)) • atom J g 0 := by
    funext j
    simp [atom, mul_add, Complex.exp_add, mul_comm]
  let D := Module.finrank ℝ (J → ℂ) + 1
  have reindex {ι : Type} [Fintype ι] (x : J → ℂ) (t : ℝ) (a g θ : ι → ℝ)
      (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1)
      (hθ : ∀ i, θ i ∈ Set.Ico (0 : ℝ) (2*Real.pi))
      (hx : x = ∑ i, (a i : ℂ) • atom J (g i) (θ i)) (ht : t = ∑ i, a i) :
      Rep x (Fintype.card ι) t := by
    let e := (Fintype.equivFin ι).symm
    exact ⟨a ∘ e,g ∘ e,θ ∘ e,fun i => ha _,fun i => hg _,fun i => hθ _,
      hx.trans (e.sum_comp _).symm,ht.trans (e.sum_comp _).symm⟩
  have red (x : J → ℂ) (r : ℕ) (t : ℝ) (h : Rep x r t) :
      ∃ n u, n ≤ D ∧ Rep x n u ∧ u ≤ t := by
    obtain ⟨a,g,θ,ha,hg,hθ,hx,rfl⟩ := h
    let t := ∑ i, a i
    have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => ha i
    by_cases hz : t = 0
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp hz
      have hx0 : x = 0 := by simpa [fun i => hzero i (Finset.mem_univ i)] using hx
      exact ⟨0,0,Nat.zero_le _,⟨0,0,0,isEmptyElim,isEmptyElim,isEmptyElim,by simpa using hx0,by simp⟩,ht⟩
    let A (i : Fin r) := atom J (g i) (θ i)
    have hmem : (t⁻¹ • x) ∈ convexHull ℝ (Set.range A) := by
      apply mem_convexHull_iff_exists_fintype.mpr
      refine ⟨Fin r,inferInstance,fun i => t⁻¹ * a i,A,fun i => mul_nonneg (inv_nonneg.mpr ht) (ha i),
        ?_,fun i => Set.mem_range_self i,?_⟩
      · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hz
      · rw [hx,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ext j
        simp [A,Pi.smul_apply,Complex.real_smul,mul_assoc]
    obtain ⟨ι,inst,z,w,hs,hi,hw,hsum,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hmem
    letI := inst
    choose k hk using fun i => hs (Set.mem_range_self i)
    change ∀ i, A (k i) = z i at hk
    refine ⟨Fintype.card ι,t,hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),
      reindex x t (fun i => t*w i) (fun i => g (k i)) (fun i => θ (k i))
        (fun i => mul_nonneg ht (hw i).le) (fun i => hg _) (fun i => hθ _) ?_ ?_, le_rfl⟩
    · calc
        x = t • (t⁻¹ • x) := by rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
        _ = _ := by
          rw [← hx',Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← hk i,smul_smul]
          ext j
          simp [Pi.smul_apply,Complex.real_smul,A]
    · rw [← Finset.mul_sum,hsum,mul_one]
  have nonemptyRep (x : J → ℂ) : ∃ r t, Rep x r t := by
    obtain ⟨N,hN,hin⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j : J, ((j : ℤ) - i).natAbs < N := by
      rcases hJ with ⟨n,hn,rfl⟩ | ⟨M,hM,rfl⟩
      · refine ⟨n,hn,fun i j => ?_⟩
        have hi := Finset.mem_Ico.mp i.prop
        have hj := Finset.mem_Ico.mp j.prop
        omega
      · refine ⟨4*M+1,by omega,fun i j => ?_⟩
        have hi := Finset.mem_Icc.mp i.prop
        have hj := Finset.mem_Icc.mp j.prop
        omega
    letI : NeZero N := ⟨hN.ne'⟩
    let idx (j : J) := ((j : ℤ) : ZMod N)
    have inj : Function.Injective idx := by
      intro i j h
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
      have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hin i j)
      exact Subtype.ext (by omega)
    let y := Function.extend idx x 0
    let z := ZMod.dft y
    let g (i : ZMod N) : ℝ := (i.val : ℝ) / N
    let b (i : ZMod N) := (N : ℂ)⁻¹ * z i
    choose φ hφ hpol using fun i => hpolar (b i)
    refine ⟨_,_,reindex x _ (fun i => ‖b i‖) g φ (fun i => norm_nonneg _) (fun i => ⟨by dsimp [g]; positivity,?_⟩) hφ ?_ rfl⟩
    · apply (div_le_one (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
      exact_mod_cast (ZMod.val_lt i).le
    · funext j
      have hh := congrFun (ZMod.dft.symm_apply_apply y) (idx j)
      rw [ZMod.invDFT_apply,show y (idx j) = x j from inj.extend_apply x 0 j] at hh
      rw [← hh,Finset.sum_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hchar : ZMod.stdAddChar (i * idx j) = atom J (g i) 0 j := by
        have he : i * idx j = (((i.val : ℤ) * (j : ℤ) : ℤ) : ZMod N) := by simp [idx]
        rw [he,ZMod.stdAddChar_coe]
        simp only [atom,g,add_zero]
        congr 1
        push_cast
        ring
      rw [phase (g i) (φ i),hchar]
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [← mul_assoc (‖b i‖ : ℂ),hpol]
      dsimp only [b,z]
      ring
  have attain (x : J → ℂ) : ∃ (r : ℕ) (a g θ : Fin r → ℝ),
      (∀ i, 0 ≤ a i) ∧ x = ∑ i, (a i : ℂ) • atom J (g i) (θ i) ∧
      ∑ i, a i ≤ atomicNorm J x := by
    obtain ⟨r₁,t₁,h₁⟩ := nonemptyRep x
    obtain ⟨r₀,L,hr₀,hL,_⟩ := red x r₁ t₁ h₁
    let P (r : ℕ) := Fin r → (Set.Icc (0 : ℝ) L × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) (2*Real.pi))
    let X (r : ℕ) (p : P r) : J → ℂ := ∑ i, ((p i).1.val : ℂ) • atom J (p i).2.1 (p i).2.2
    let W (r : ℕ) (p : P r) : ℝ := ∑ i, (p i).1.val
    let S (r : ℕ) : Set ℝ := W r '' {p | X r p = x}
    have comp (r : ℕ) : IsCompact (S r) := by
      have cX : Continuous (X r) := by
        apply continuous_pi
        intro j
        simp only [X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atom]
        unfold P
        fun_prop
      have cW : Continuous (W r) := by unfold W P; fun_prop
      exact (isClosed_eq cX continuous_const).isCompact.image cW
    let U := ⋃ n : Fin (D+1), S n
    have cU : IsCompact U := isCompact_iUnion fun n => comp n.val
    have mem (n : ℕ) (u : ℝ) (hn : n ≤ D) (h : Rep x n u) (hu : u ≤ L) : u ∈ U := by
      obtain ⟨a,g,θ,ha,hg,hθ,hx,rfl⟩ := h
      apply Set.mem_iUnion.mpr
      refine ⟨⟨n,by omega⟩, (fun i => (⟨a i,ha i,?_⟩,⟨g i,hg i⟩,⟨θ i,(hθ i).1,(hθ i).2.le⟩)),hx.symm,rfl⟩
      exact (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans hu
    have mL := mem r₀ L hr₀ hL le_rfl
    obtain ⟨v,hv,hmin⟩ := cU.exists_isMinOn ⟨L,mL⟩ continuous_id.continuousOn
    obtain ⟨n,p,hp,rfl⟩ := Set.mem_iUnion.mp hv
    refine ⟨n,fun i => (p i).1.val,fun i => (p i).2.1,fun i => (p i).2.2,
      fun i => (p i).1.prop.1,hp.symm,?_⟩
    apply le_csInf
    · obtain ⟨a,g,θ,ha,hg,hθ,hx,ht⟩ := hL
      exact ⟨L,r₀,a,g,θ,ha,hg,hθ,hx,ht⟩
    · rintro t ⟨r,a,g,θ,ha,hg,hθ,hx,ht⟩
      obtain ⟨k,u,hk,hu,hut⟩  := red x r t ⟨a,g,θ,ha,hg,hθ,hx,ht⟩
      by_cases h : u ≤ L
      · exact (hmin (mem k u hk hu h)).trans hut
      · exact (hmin mL).trans ((le_of_not_ge h).trans hut)
  let pair (x : J → ℂ) := ∑ j, star (x j) * q j
  have obj (x : J → ℂ) : dualObjective J T x q = (pair x).re := by
    unfold dualObjective pair
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rfl
    · simp [hq.1 j h]
  have pairSum {r : ℕ} (z : Fin r → ℂ) (g θ : Fin r → ℝ) :
      pair (∑ i, z i • atom J (g i) (θ i)) =
        ∑ i, star (z i) * (Complex.exp (-(Complex.I * (θ i : ℂ))) * dualPoly J q (g i)) := by
    simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
      Finset.sum_mul, mul_assoc, ← dualPoly_inner_atom, Finset.mul_sum]
    exact Finset.sum_comm
  have sat (z : ℂ) : star z * csign z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · simp [hz,csign]
    rw [csign, mul_div_assoc', Complex.star_def, Complex.conj_mul', sq]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  have objSignal : dualObjective J T (signal J f c) q = ∑ k, ‖c k‖ := by
    rw [obj,signal,pairSum]
    simp only [Complex.ofReal_zero,mul_zero,neg_zero,Complex.exp_zero,one_mul,hq.2.1,sat,Complex.re_sum,Complex.ofReal_re]
  have ub : atomicNorm J (signal J f c) ≤ ∑ i, ‖c i‖ := by
    choose θ hθ he using fun i => hpolar (c i)
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro t ⟨r,a,g,b,ha,_,_,_,rfl⟩
      exact Finset.sum_nonneg fun i _ => ha i
    · refine ⟨s,fun i => ‖c i‖,f,θ,fun _ => norm_nonneg _,hf,hθ,?_,rfl⟩
      apply Finset.sum_congr rfl
      intro i _
      rw [phase (f i) (θ i),smul_smul,he]
  have awrap (g b : ℝ) (hw : wrapDist g b = 0) : atom J g 0 = atom J b 0 := by
    have hd := sub_eq_zero.mp (abs_eq_zero.mp hw)
    let n := round (g-b)
    have hg : g = b + (n : ℝ) := by dsimp [n]; linarith
    funext j
    simp only [atom,add_zero,hg]
    have he : Complex.I * (↑(2 * Real.pi * (b + (n : ℝ)) * (j : ℝ)) : ℂ) =
        Complex.I * (↑(2 * Real.pi * b * (j : ℝ)) : ℂ) +
          (((n * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by push_cast; ring
    rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  intro x hx hne
  by_contra! hle
  obtain ⟨r,a,g,θ,ha,he,hcost⟩ := attain x
  let E (i : Fin r) := Complex.exp (-(Complex.I * (θ i : ℂ))) * dualPoly J q (g i)
  have normE (i) : ‖E i‖ = ‖dualPoly J q (g i)‖ := by
    simp [E, norm_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
  have bound (i) : (E i).re ≤ 1 := (Complex.re_le_norm _).trans ((normE i) ▸ hbound (g i))
  have objX : ∑ i, a i * (E i).re = ∑ k, ‖c k‖ := by
    rw [← objSignal, ← hagree x hx, obj, he, pairSum, Complex.re_sum]
    simp [E,Complex.mul_re]
  have gap : ∑ i, a i * (1 - (E i).re) = 0 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,objX]
    exact sub_eq_zero.mpr (le_antisymm (hcost.trans (hle.trans ub)) (by
      rw [← objX]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (ha i) (bound i)))
  have supp (i : Fin r) (hi : a i ≠ 0) : ∃ k, wrapDist (g i) (f k) = 0 := by
    by_contra! h
    have hlt := (Complex.re_le_norm (E i)).trans_lt ((normE i) ▸ hq.2.2 (g i) h)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (ha j) (sub_nonneg.mpr (bound j)))).mp gap i (Finset.mem_univ i)
    exact (mul_ne_zero hi (sub_ne_zero.mpr hlt.ne')) hz
  let d (i : Fin r) (k : Fin s) : ℂ := if h : a i ≠ 0 then
    if (supp i h).choose = k then (a i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) else 0 else 0
  have de (i) (j : J) : ∑ k, d i k * atom J (f k) 0 j = (a i : ℂ) * atom J (g i) (θ i) j := by
    by_cases h : a i = 0
    · simp [d,h]
    · rw [phase (g i) (θ i),Pi.smul_apply,smul_eq_mul,awrap _ _ (supp i h).choose_spec]
      simp [d,h,ite_mul,mul_assoc]
  let b (k : Fin s) := ∑ i, d i k
  have xb (j : J) : x j = ∑ k, b k * atom J (f k) 0 j := by
    rw [he]
    simp only [b,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin s)), Finset.sum_congr rfl (fun i _ => de i j)]
  have bc := hinj (fun k => b k - c k) (by
    intro j hj
    simp only [sub_mul,Finset.sum_sub_distrib,← xb, hx j hj,signal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_self])
  apply hne
  funext j
  rw [xb]
  simp only [signal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [sub_eq_zero.mp (show b k - c k = 0 from congrFun bc k)]

end CSOffTheGrid
