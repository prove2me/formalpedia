-- Prove2me | solution 1 for MayersQKD.accepted_information_continuity
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:28:49.041169+00:00
-- url     : https://prove2.me/submissions/84495ffc-0ae9-4ca0-8b0d-1988e651a48d

import Mathlib
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_11.hex_7b.Def_MayersQKD_Bits
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_28.hex_5d.Def_MayersQKD_transcript
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect

open MayersQKD MayersBC Classical WildeQIT
open scoped ComplexConjugate
variable {n r m : ℕ}

private lemma atom (x u v : ℝ) (hx : 0 ≤ x) (hu : x ≤ u) (hv : x ≤ v)
    (hu1 : u ≤ 1) :
    x * Real.logb 2 (x / v) - x * Real.logb 2 u ≤
      |x - u*v| * (1 - Real.log u) / Real.log 2 := by
  have hL := Real.log_nonpos (hx.trans hu) hu1
  unfold Real.logb
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  have hn := mul_nonneg (abs_nonneg (x-u*v)) (show 0 ≤ 1 - Real.log u by linarith)
  rcases hx.eq_or_lt with h|h
  · simpa [← h] using hn
  have uv := h.trans_le hu
  have vv := h.trans_le hv
  have hl := Real.log_nonpos (div_nonneg hx vv.le) ((div_le_one vv).mpr hv)
  by_cases hxy : x ≤ u*v
  · have H := Real.log_le_log (div_pos h vv) ((div_le_iff₀ vv).mpr hxy)
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left H hx)).trans hn
  rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hxy))]
  have hh := Real.log_le_sub_one_of_pos (div_pos (div_pos h vv) uv)
  rw [Real.log_div (by positivity) uv.ne'] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (mul_pos uv vv).le
  rw [show u*v*(x/v/u-1) = x-u*v by field_simp] at hh'
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge hxy)) hl]

private lemma row (m : ℕ) (u d : ℝ) (hd : 0 ≤ d) (hdu : d ≤ 2*u) :
    d * (1 - Real.log u) / Real.log 2 ≤
    (4 * ((m:ℝ)+1)) * (Real.sqrt d * Real.sqrt (2*u + 2/2^m)) := by
  have hu : 0 ≤ u := by linarith
  rcases hu.eq_or_lt with h|h
  · have : d = 0 := by linarith
    simp [this]
  let z := 1 / ((2:ℝ)^m * u)
  have hz : 0 < z := by unfold z; positivity
  have hr := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt z / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hz.le] at hr
  have hlog : Real.log z = -((m:ℝ)*Real.log 2 + Real.log u) := by
    unfold z
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one,
      Real.log_mul (by positivity) h.ne', Real.log_pow, zero_sub]
  have hb : 1 - Real.log u ≤ ((m:ℝ)+1) + Real.sqrt z := by
    nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) m)]
  let g := 2*u + 2/(2:ℝ)^m
  have hg : 0 ≤ g := by unfold g; positivity
  have h₁ : Real.sqrt d ≤ Real.sqrt g := Real.sqrt_le_sqrt
    (hdu.trans (le_add_of_nonneg_right (by positivity)))
  have h₂ : Real.sqrt d * Real.sqrt z ≤ Real.sqrt g := by
    rw [← Real.sqrt_mul hd]
    apply Real.sqrt_le_sqrt
    refine (mul_le_mul_of_nonneg_right hdu hz.le).trans ?_
    rw [show 2*u*z = 2/(2:ℝ)^m by unfold z; field_simp]
    exact le_add_of_nonneg_left (by positivity)
  have h₃ : Real.sqrt d * (1 - Real.log u) ≤
      (4 * ((m:ℝ)+1) * Real.log 2) * Real.sqrt g := by
    refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add]
    have hc : (m:ℝ)+1+1 ≤ 4*((m:ℝ)+1)*Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) m]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (m:ℝ)+1),
      h₂, mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg g)]
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  have hh := mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg d)
  rw [← mul_assoc, Real.mul_self_sqrt hd] at hh
  exact hh.trans_eq (by unfold g; ring)

private lemma info {V : Type} [Fintype V] (P : FinDist (Bits m × V)) :
    mutualInfo P ≤ 8*((m:ℝ)+1)*Real.sqrt
      (∑ b, ∑ v, |P.prob (b,v) - P.fst.prob b * P.snd.prob v|) := by
  let d := fun b => ∑ v, |P.prob (b,v) - P.fst.prob b * P.snd.prob v|
  let g := fun b => 2 * P.fst.prob b + 2/(2:ℝ)^m
  have hd (b) : 0 ≤ d b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg (b) : 0 ≤ g b := by unfold g; have := P.fst.nonneg b; positivity
  have hsum : ∑ b, g b = 4 := by
    unfold g
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.fst.sum_eq_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Bits m) : ℝ) = 2^m := by simp [Bits,ZMod.card]
    rw [hc]; field_simp; ring
  have hrow (b) : d b ≤ 2 * P.fst.prob b := by
    calc
      _ ≤ ∑ v, (P.prob (b,v) + P.fst.prob b * P.snd.prob v) := by
        refine Finset.sum_le_sum fun v _ => ?_
        exact abs_sub_le_iff.mpr (by constructor <;> linarith [P.nonneg (b,v), mul_nonneg (P.fst.nonneg b) (P.snd.nonneg v)])
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.snd.sum_eq_one,
                        ← FinDist.fst_prob]; ring
  have he : mutualInfo P = ∑ b, ∑ v, (P.prob (b,v) *
      Real.logb 2 (P.prob (b,v) / P.snd.prob v) - P.prob (b,v) * Real.logb 2 (P.fst.prob b)) := by
    unfold mutualInfo entropy condEntropy
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← FinDist.fst_prob]
    ring
  rw [he]
  refine le_trans (b := 4*((m:ℝ)+1) * ∑ b, Real.sqrt (d b) * Real.sqrt (g b)) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => le_trans ?_ (row m _ _ (hd b) (hrow b))
    unfold d
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => atom _ _ _ (P.nonneg _) ?_ ?_ (P.fst.prob_le_one _)
    · exact Finset.single_le_sum (f := fun i => P.prob (b,i)) (fun i _ => P.nonneg _) (Finset.mem_univ v)
    · exact Finset.single_le_sum (f := fun i => P.prob (i,v)) (fun i _ => P.nonneg _) (Finset.mem_univ b)
  · refine (mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hd hg)
      (by positivity : 0 ≤ 4*((m:ℝ)+1))).trans ?_
    rw [hsum, show Real.sqrt 4 = 2 by norm_num]
    unfold d
    exact le_of_eq (by ring)
private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]

variable {N : ℕ}

private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma complete (A : Attack n r m) (t : Transcript A.Seed n r m)
    (v : EuclideanSpace ℂ A.Mem) :
    ∑ y, ‖A.K t y v‖^2 = ‖v‖^2 := by
  have h := A.K_complete t
  unfold IsMeasurement at h
  have eq : ∑ y, inner ℂ (A.K t y v) (A.K t y v) = inner ℂ v v := by
    simp_rw [← LinearMap.adjoint_inner_right]
    change ∑ y, inner ℂ v ((LinearMap.adjoint (A.K t y) ∘ₗ A.K t y) v) = _
    rw [← inner_sum, ← LinearMap.sum_apply, h, LinearMap.id_apply]
  have hx (x : EuclideanSpace ℂ A.Mem) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum,hx] using congrArg Complex.re eq

private lemma measureSum (A : Attack n r m) (s : A.Seed) (θ : Bases n) (a : Bits n) :
    ∑ w, ‖A.M s w (bb84State θ a)‖^2 = 1 := by
  let ψ := bb84State θ a
  have complete := A.M_complete s
  unfold IsMeasurement at complete
  have he : ∑ w, inner ℂ (A.M s w ψ) (A.M s w ψ) = 1 := by
    simp_rw [← LinearMap.adjoint_inner_right]
    change ∑ w, inner ℂ ψ ((LinearMap.adjoint (A.M s w) ∘ₗ A.M s w) ψ) = _
    rw [← inner_sum, ← LinearMap.sum_apply, complete, LinearMap.id_apply, orthoState, if_pos rfl]
  have hx (x : EuclideanSpace ℂ A.Mem) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum,hx,Complex.one_re] using congrArg Complex.re he


private abbrev Test (A : Attack n r m) :=
  A.Seed → Bits n → Bases n → Finset (Fin n) → Bits n → Prop

private noncomputable def weight (A : Attack n r m) (T : Test A) : ℝ :=
  ∑ s, A.seedLaw.prob s * ∑ x : Bits n, ∑ θ : Bases n, ∑ R : Finset (Fin n),
    ∑ _f : HashMatrix r m (blockLen n), ∑ w : Bits n,
      if T s x θ R w then
        (1/4:ℝ)^n * (1/2:ℝ)^n * (1/2:ℝ)^((r+m)*blockLen n) *
          ‖A.M s w (bb84State θ x)‖^2 else 0

private lemma factor (A : Attack n r m) (δ : ℝ) (μ : FinDist (Bits m)) (T : Test A)
    (C : Bool → Prop) (B : Bits m → Prop) :
    mass (jointWeight A δ μ) (fun ω =>
      (T ω.2.1 ω.2.2.2.1 ω.2.2.2.2.1 ω.2.2.2.2.2.1 ω.2.2.2.2.2.2.2.1 ∧ C ω.1) ∧ B ω.2.2.1) =
      (∑ c, if C c then (1/2:ℝ) else 0) * weight A T *
        ∑ b, if B b then μ.prob b else 0 := by
  unfold mass weight
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_prod_type, jointWeight, runWeight, runKernel]
  simp only [Finset.mul_sum, Finset.sum_mul]
  iterate 5 refine Finset.sum_congr rfl fun _ _ => ?_
  rename_i x _ θ _ R _ f _ w _
  by_cases ht : T s x θ R w <;> by_cases hc : C c <;> by_cases hb : B b <;>
    simp only [ht,hc,hb, and_true, and_false, if_true, if_false,
      Finset.sum_const_zero, zero_mul, mul_zero, ← Finset.mul_sum, complete]
  ring

private lemma weightOne (A : Attack n r m) :
    weight A (fun _ _ _ _ _ => True) = 1 := by
  have hc : (Fintype.card (HashMatrix r m (blockLen n)) : ℝ) = 2^((r+m)*blockLen n) := by
    change (Fintype.card ((Fin r ⊕ Fin m) → Fin (blockLen n) → ZMod 2) : ℝ) = _
    simp [ZMod.card, ← pow_mul, Nat.mul_comm]
  have hb : (Fintype.card (Bits n) : ℝ) = 2^n := by simp [Bits,ZMod.card]
  have ht : (Fintype.card (Bases n) : ℝ) = 2^n := by simp [Bases]
  have hr : (Fintype.card (Finset (Fin n)) : ℝ) = 2^n := by simp
  unfold weight
  simp only [if_true, ← Finset.mul_sum, measureSum, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hc, hb, ht, hr]
  rw [← Finset.sum_mul, A.seedLaw.sum_eq_one, one_mul]
  simp only [div_pow, one_pow, show (4:ℝ)^n = (2:ℝ)^n * 2^n by rw [← mul_pow]; norm_num]
  field_simp

private lemma passFacts (A : Attack n r m) (δ : ℝ) (μ : FinDist (Bits m)) :
    let W := jointWeight A δ μ
    let E := fun ω : Sample A => runPass A δ ω.2.1 ω.2.2 ∧ ω.1 = true
    passProb A δ μ ≤ 1 ∧ passProb A δ μ = 2 * mass W E ∧
      ∀ b, mass W (fun ω => E ω ∧ ω.2.2.1 = b) = mass W E * μ.prob b := by
  let T : Test A := fun s x θ R w => TestAccepted δ θ (A.commit s) x w R
  have hp : passProb A δ μ = weight A T := by
    have h := factor A δ μ T (fun _ => True) (fun _ => True)
    simp only [and_true, if_true, Fintype.sum_bool, μ.sum_eq_one, mul_one,
      show (1/2:ℝ)+1/2 = 1 by norm_num, one_mul] at h
    exact h
  have he := factor A δ μ T (· = true) (fun _ => True)
  simp only [and_true, if_true, Fintype.sum_bool, μ.sum_eq_one, mul_one,
    Bool.false_eq_true, if_false, add_zero] at he
  refine ⟨?_, hp.trans ?_, fun b => ?_⟩
  · have h := factor A δ μ (fun _ _ _ _ _ => True) (fun _ => True) (fun _ => True)
    simp only [and_true, if_true, Fintype.sum_bool, μ.sum_eq_one, mul_one, weightOne,
      show (1/2:ℝ)+1/2 = 1 by norm_num] at h
    refine le_trans ?_ h.le
    unfold passProb mass
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => jointWeight_nonneg A δ μ x)
    intro x _
    simp
  · exact (show weight A T = 2 * (1/2 * weight A T) by ring).trans
      (congrArg (fun z : ℝ => 2*z) he.symm)
  · have h := factor A δ μ T (· = true) (· = b)
    simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, add_zero] at h
    rw [Finset.sum_eq_single b] at h
    · simp only at h
      exact h.trans (congrArg (fun z : ℝ => z * μ.prob b) he.symm)
    · intro i _ hi; simp [hi]
    · simp

private lemma transfer {Ω V : Type} [Fintype Ω] [Fintype V]
    (W : Ω → ℝ) (hw : ∀ x, 0 ≤ W x) (E : Ω → Prop) (X : Ω → Bits m) (Y : Ω → V)
    (μ : FinDist (Bits m)) (a : ℝ) (ha : a ≤ 1) (he : a = 2 * mass W E)
    (hb : ∀ b, mass W (fun x => E x ∧ X x = b) = mass W E * μ.prob b) :
    let p := fun b v => 2 * mass W (fun x => E x ∧ X x = b ∧ Y x = v)
    condInfo W hw E X Y * a ≤
      8*((m:ℝ)+1)*Real.sqrt (∑ b, ∑ v, |p b v - μ.prob b * ∑ i, p i v|) := by
  intro p
  unfold condInfo
  split
  next h =>
    let P := condLaw W hw E (fun x => (X x,Y x)) h
    have hpos : 0 < a := he.symm ▸ (by positivity : 0 < 2 * mass W E)
    have hp (b v) : p b v = a * P.prob (b,v) := by
      unfold p P condLaw
      simp only [Prod.mk.injEq, he]
      field_simp
    have hf (b) : P.fst.prob b = μ.prob b := by
      rw [FinDist.fst_prob]
      unfold P condLaw
      simp only [Prod.mk.injEq, ← Finset.sum_div]
      rw [div_eq_iff h.ne', mul_comm, ← hb]
      unfold mass
      refine Eq.trans ?_ (Finset.sum_fiberwise _ Y W)
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp [and_assoc]
    let D := ∑ b, ∑ v, |P.prob (b,v) - P.fst.prob b * P.snd.prob v|
    have hd : (∑ b, ∑ v, |p b v - μ.prob b * ∑ i, p i v|) = a * D := by
      unfold D
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hp, ← Finset.mul_sum, ← FinDist.snd_prob, hf]
      conv_rhs => lhs; rw [← abs_of_pos hpos]
      rw [← abs_mul]
      congr 1
      ring
    rw [hd, Real.sqrt_mul hpos.le]
    refine (mul_le_mul_of_nonneg_right (info P) hpos.le).trans ?_
    have hsq : a ≤ Real.sqrt a := by
      nlinarith [Real.sq_sqrt hpos.le, Real.sqrt_nonneg a]
    change 8*((m:ℝ)+1)*Real.sqrt D * a ≤ _
    rw [mul_assoc, mul_comm (Real.sqrt D)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg D))
      (by positivity)
  next => rw [zero_mul]; positivity

theorem solution (n r m : ℕ) (δ : ℝ)
    (A : Attack n r m) (prior : WildeQIT.FinDist (Bits m)) :
    let p := fun (b : Bits m) (v : View A) =>
      2 * mass (jointWeight A δ prior) (fun ω =>
        (runPass A δ ω.2.1 ω.2.2 ∧ ω.1 = true) ∧ ω.2.2.1 = b ∧ viewOf A δ ω = v)
    secrecyInfo A δ prior * passProb A δ prior ≤
      8 * ((m:ℝ) + 1) * Real.sqrt (∑ b, ∑ v, |p b v - prior.prob b * ∑ b', p b' v|) := by
  obtain ⟨ha,he,hb⟩ := passFacts A δ prior
  exact transfer (jointWeight A δ prior) (jointWeight_nonneg A δ prior)
    (fun ω => runPass A δ ω.2.1 ω.2.2 ∧ ω.1 = true) (fun ω => ω.2.2.1)
    (viewOf A δ) prior (passProb A δ prior) ha he hb
