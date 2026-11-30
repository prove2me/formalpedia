-- Prove2me | solution 1 for OAI.EuclideanFiveColor.binary_centers_separated
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-26T12:57:52.313074+00:00
-- url     : https://prove2.me/submissions/13464cc5-2827-4b5d-acb1-218c6d2709dd

import Mathlib
import Definitions.hex_eb.hex_83.Def_OAIQ5T4002

section
-- module Solutions.OAIQ5_T4.Compat
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglePeriodPositive _root_.OAI.EuclideanFiveColor.instFactNeENNRealOfNatTop_solutions
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_right {α : Sort _} {p : Prop} {_ : Decidable p} {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_Expansion
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglePeriodPositive _root_.OAI.EuclideanFiveColor.instFactNeENNRealOfNatTop_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma positive_log_difference_bound {u v m C : ℝ} (hm : 0 < m)
    (hu : m ≤ u) (hv : m ≤ v) (hC : 0 ≤ C) (hd : |u-v| ≤ C) :
    |Real.log u-Real.log v| ≤ C/m := by
  have hu' : 0 < u := hm.trans_le hu
  have hv' : 0 < v := hm.trans_le hv
  have haux : ∀ a b : ℝ, m ≤ a → m ≤ b → a-b ≤ C → Real.log a-Real.log b ≤ C/m := by
    intro a b ha hb hab
    have ha' := hm.trans_le ha
    have hb' := hm.trans_le hb
    have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    rw [Real.log_div ha'.ne' hb'.ne'] at h
    have he : a/b-1=(a-b)/b := by field_simp
    rw [he] at h
    exact h.trans ((div_le_div_of_nonneg_right hab hb'.le).trans
      (div_le_div_of_nonneg_left hC hm hb))
  exact abs_le.mpr ⟨by have h := haux v u hv hu (by linarith [neg_le_abs (u-v)]); linarith,
    haux u v hu hv (le_trans (le_abs_self _) hd)⟩
lemma controlled_interval_derivative {f' : ℝ → ℝ} {K : ℝ≥0} {a b e : ℝ}
    (hlip : LipschitzWith K f') (_hab : a ≤ b) (he : (K : ℝ)*(b-a) ≤ e)
    (hmid : 1+e ≤ f' ((a+b)/2)) {t : ℝ} (ht : t ∈ Icc a b) :
    1+e/2 ≤ f' t := by
  have hdist : |t-(a+b)/2| ≤ (b-a)/2 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have h := hlip.dist_le_mul t ((a+b)/2)
  rw [Real.dist_eq,Real.dist_eq] at h
  have hm := mul_le_mul_of_nonneg_left hdist K.2
  have hn := neg_le_abs (f' t-f' ((a+b)/2))
  nlinarith
lemma controlled_interval_expands {f f' : ℝ → ℝ} {K : ℝ≥0} {a b e : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hlip : LipschitzWith K f') (hab : a ≤ b)
    (he : (K : ℝ)*(b-a) ≤ e) (hmid : 1+e ≤ f' ((a+b)/2)) :
    (1+e/2)*(b-a) ≤ f b-f a := by
  apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) _ a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab
  intro t ht
  rw [(hd t).deriv]
  exact controlled_interval_derivative hlip hab he hmid (interior_subset ht)
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
variable {f D : ℕ → ℝ → ℝ}
lemma iterComposition_hasDeriv (hd : ∀ n x, HasDerivAt (f n) (D n x) x) (n : ℕ) (x : ℝ) :
    HasDerivAt (iterComposition f n) (iterDerivative f D n x) x := by
  induction n with
  | zero => exact hasDerivAt_id x
  | succ n ih => exact (hd n _).comp x ih
lemma iterDerivative_pos (hD : ∀ n x, 0 < D n x) (n : ℕ) (x : ℝ) :
    0 < iterDerivative f D n x := by
  induction n with
  | zero => norm_num [iterDerivative]
  | succ n ih => exact mul_pos (hD n _) ih
lemma iterComposition_strictMono (hd : ∀ n x, HasDerivAt (f n) (D n x) x)
    (hD : ∀ n x, 0 < D n x) (n : ℕ) : StrictMono (iterComposition f n) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(iterComposition_hasDeriv hd n x).deriv]
  exact iterDerivative_pos hD n x
lemma iterDerivative_log_oscillation (hd : ∀ n x, HasDerivAt (f n) (D n x) x)
    (hD : ∀ n x, (1/2 : ℝ) ≤ D n x) {K : ℝ≥0}
    (hK : ∀ n, LipschitzWith K (D n)) {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (N : ℕ) :
    |Real.log (iterDerivative f D N x)-Real.log (iterDerivative f D N y)| ≤
      2*(K : ℝ)*(∑ n ∈ Finset.range N, (iterComposition f n b-iterComposition f n a)) := by
  rcases K with ⟨K,hKpos⟩
  change |Real.log (iterDerivative f D N x)-Real.log (iterDerivative f D N y)| ≤
    2*K*(∑ n ∈ Finset.range N, (iterComposition f n b-iterComposition f n a))
  have hp : ∀ n t, 0 < D n t := fun n t => lt_of_lt_of_le (by norm_num) (hD n t)
  induction N with
  | zero => simp [iterDerivative]
  | succ n ih =>
    have hm := (iterComposition_strictMono hd hp n).monotone
    have hu := hm hx.1
    have hv := hm hx.2
    have hu' := hm hy.1
    have hv' := hm hy.2
    have hab : 0 ≤ iterComposition f n b-iterComposition f n a := by linarith
    have hdist : |iterComposition f n x-iterComposition f n y| ≤
        iterComposition f n b-iterComposition f n a := by
      rw [abs_le]; constructor <;> linarith
    have hkd := (hK n).dist_le_mul (iterComposition f n x) (iterComposition f n y)
    change |D n (iterComposition f n x)-D n (iterComposition f n y)| ≤
      K*|iterComposition f n x-iterComposition f n y| at hkd
    have hC := mul_nonneg hKpos hab
    have hh := positive_log_difference_bound (by norm_num : (0 : ℝ)<1/2)
      (hD n (iterComposition f n x)) (hD n (iterComposition f n y)) hC
      (hkd.trans (mul_le_mul_of_nonneg_left hdist hKpos))
    simp only [iterDerivative,Real.log_mul (hp n _).ne' (iterDerivative_pos hp n _).ne',
      Finset.sum_range_succ]
    have ht := abs_add_le (Real.log (D n (iterComposition f n x))-Real.log (D n (iterComposition f n y)))
      (Real.log (iterDerivative f D n x)-Real.log (iterDerivative f D n y))
    have he : Real.log (D n (iterComposition f n x)) + Real.log (iterDerivative f D n x) -
      (Real.log (D n (iterComposition f n y)) + Real.log (iterDerivative f D n y)) =
      (Real.log (D n (iterComposition f n x))-Real.log (D n (iterComposition f n y)))+
      (Real.log (iterDerivative f D n x)-Real.log (iterDerivative f D n y)) := by ring
    rw [he]
    exact ht.trans ((add_le_add hh ih).trans_eq (by ring))
lemma iterDerivative_ratio_bound (hd : ∀ n x, HasDerivAt (f n) (D n x) x)
    (hD : ∀ n x, (1/2 : ℝ) ≤ D n x) {K : ℝ≥0}
    (hK : ∀ n, LipschitzWith K (D n)) {a b x y M : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (N : ℕ) (hM : 2*(K : ℝ)*(∑ n ∈ Finset.range N, (iterComposition f n b-iterComposition f n a)) ≤ M) :
    iterDerivative f D N x ≤ Real.exp M * iterDerivative f D N y := by
  have hp : ∀ n t, 0 < D n t := fun n t => lt_of_lt_of_le (by norm_num) (hD n t)
  have h := (le_abs_self _).trans ((iterDerivative_log_oscillation hd hD hK hx hy N).trans hM)
  have hex := Real.exp_le_exp.mpr h
  rw [Real.exp_sub,Real.exp_log (iterDerivative_pos hp N x),Real.exp_log (iterDerivative_pos hp N y)] at hex
  exact (div_le_iff₀ (iterDerivative_pos hp N y)).mp hex
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set
namespace EuclideanFiveColor
lemma eventually_reaches_threshold {l : ℕ → ℝ} {q L : ℝ} (hq : 1 < q) (h0 : 0 < l 0)
    (hstep : ∀ n, l n < L → q*l n ≤ l (n+1)) : ∃ N, L ≤ l N := by
  by_contra hex
  have hlt : ∀ n, l n < L := fun n => lt_of_not_ge (fun h => hex ⟨n,h⟩)
  have hp : ∀ n, 0 < l n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (mul_pos (lt_trans zero_lt_one hq) ih).trans_le (hstep n (hlt n))
  have hm : Monotone l := monotone_nat_of_le_succ fun n => by nlinarith [hstep n (hlt n),hp n]
  have hg : ∀ n : ℕ, (n : ℝ)*((q-1)*l 0) ≤ l n := by
    intro n
    induction n with
    | zero => simpa using h0.le
    | succ n ih =>
      rw [Nat.cast_add,Nat.cast_one]
      have hl := hm (Nat.zero_le n)
      have h := hstep n (hlt n)
      have ht := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq.le)
      nlinarith
  have hc : 0 < (q-1)*l 0 := mul_pos (sub_pos.mpr hq) h0
  obtain ⟨N,hN⟩ := exists_nat_gt (L/((q-1)*l 0))
  have hn : L < (N : ℝ)*((q-1)*l 0) := (div_lt_iff₀ hc).mp hN
  exact (hlt N).not_ge (hn.le.trans (hg N))
lemma first_expansion_threshold {l : ℕ → ℝ} {q U L : ℝ} (hq : 1 < q) (h0 : 0 < l 0)
    (hsmall : l 0 < L) (hU : 0 ≤ U)
    (hstep : ∀ n, l n < L → q*l n ≤ l (n+1))
    (hupper : ∀ n, l (n+1) ≤ U*l n) :
    ∃ N, L ≤ l N ∧ l N ≤ U*L ∧ (∀ n < N, l n < L) ∧
      (q-1)*(∑ n ∈ Finset.range N, l n) ≤ l N := by
  have hex := eventually_reaches_threshold hq h0 hstep
  let N := Nat.find hex
  have hN : L ≤ l N := Nat.find_spec hex
  have hbefore : ∀ n < N, l n < L := fun n hn => lt_of_not_ge (Nat.find_min hex hn)
  have hNpos : 0 < N := by
    by_contra h
    have hzero : N=0 := Nat.eq_zero_of_not_pos h
    rw [hzero] at hN
    exact hsmall.not_ge hN
  have hup : l N ≤ U*L := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNpos)
    rw [hn]
    exact (hupper n).trans (mul_le_mul_of_nonneg_left (hbefore n (by omega)).le hU)
  have hsum : ∀ n ≤ N, (q-1)*(∑ i ∈ Finset.range n, l i) ≤ l n-l 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hs := hstep n (hbefore n (by omega))
      rw [Finset.sum_range_succ,mul_add]
      nlinarith
  exact ⟨N,hN,hup,hbefore,(hsum N le_rfl).trans (by linarith)⟩
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma exists_expanding_word {ι : Type*} {F D : ι → ℝ → ℝ} {K : ℝ≥0} {e U L a b : ℝ}
    (hd : ∀ j x, HasDerivAt (F j) (D j x) x)
    (hp : ∀ j x, (1/2 : ℝ) ≤ D j x) (hup : ∀ j x, D j x ≤ U)
    (hK : ∀ j, LipschitzWith K (D j)) (hlarge : ∀ x, ∃ j, 1+e ≤ D j x)
    (he : 0 < e) (hKL : (K : ℝ)*L ≤ e) (hU : 0 ≤ U)
    (hab : a < b) (hsmall : b-a < L) :
    ∃ w : ℕ → ι, ∃ N : ℕ,
      L ≤ iterComposition (fun n => F (w n)) N b-iterComposition (fun n => F (w n)) N a ∧
      iterComposition (fun n => F (w n)) N b-iterComposition (fun n => F (w n)) N a ≤ U*L ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        iterDerivative (fun n => F (w n)) (fun n => D (w n)) N x ≤
          Real.exp (4*(K : ℝ)*U*L/e)*iterDerivative (fun n => F (w n)) (fun n => D (w n)) N y := by
  choose j hj using hlarge
  let A : ℕ → ℝ × ℝ := fun n => Nat.rec (a,b)
    (fun _ p => (F (j ((p.1+p.2)/2)) p.1,F (j ((p.1+p.2)/2)) p.2)) n
  let w : ℕ → ι := fun n => j (((A n).1+(A n).2)/2)
  let f : ℕ → ℝ → ℝ := fun n => F (w n)
  let d : ℕ → ℝ → ℝ := fun n => D (w n)
  have hd' : ∀ n x, HasDerivAt (f n) (d n x) x := fun n x => hd (w n) x
  have hp' : ∀ n x, 0 < d n x := fun n x => (by norm_num : (0 : ℝ)<1/2).trans_le (hp (w n) x)
  have hends : ∀ n, (A n).1=iterComposition f n a ∧ (A n).2=iterComposition f n b := by
    intro n
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      change f n (A n).1=iterComposition f (n+1) a ∧ f n (A n).2=iterComposition f (n+1) b
      rw [ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  let l : ℕ → ℝ := fun n => iterComposition f n b-iterComposition f n a
  have hpos : ∀ n, 0 < l n := fun n => sub_pos.mpr (iterComposition_strictMono hd' hp' n hab)
  have hstep : ∀ n, l n < L → (1+e/2)*l n ≤ l (n+1) := by
    intro n hln
    apply controlled_interval_expands (hd' n) (hK (w n))
      (iterComposition_strictMono hd' hp' n hab).le
    · exact (mul_le_mul_of_nonneg_left hln.le K.2).trans hKL
    · simpa only [d,w,(hends n).1,(hends n).2] using hj (((A n).1+(A n).2)/2)
  have hupper : ∀ n, l (n+1) ≤ U*l n := by
    intro n
    exact image_sub_le_mul_sub_of_deriv_le (fun x => (hd' n x).differentiableAt)
      (fun x => by rw [(hd' n x).deriv]; exact hup (w n) x)
      (iterComposition_strictMono hd' hp' n hab).le
  obtain ⟨N,hN,hNu,_,hsum⟩ := first_expansion_threshold (by linarith : 1 < 1+e/2)
    (hpos 0) hsmall hU hstep hupper
  refine ⟨w,N,hN,hNu,fun x hx y hy => ?_⟩
  apply iterDerivative_ratio_bound hd' (fun n x => hp (w n) x) (fun n => hK (w n)) hx hy N
  change 2*(K : ℝ)*(∑ n ∈ Finset.range N, l n) ≤ 4*(K : ℝ)*U*L/e
  apply (le_div_iff₀ he).mpr
  have hsum' : e/2*(∑ n ∈ Finset.range N, l n) ≤ U*L := by
    simpa only [add_sub_cancel_left] using hsum.trans hNu
  have hmul := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℝ)≤4*(K : ℝ))
  nlinarith
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma line_lipschitzOn_image_bound {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) : volume (f '' s) ≤ (K : ℝ≥0∞)*volume s := by
  have h := hf.hausdorffMeasure_image_le (by norm_num : (0 : ℝ)≤1)
  simpa only [hausdorffMeasure_real,ENNReal.rpow_one] using h
lemma interval_defect_image_bound {f : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0} {A : Set ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b))
    (hK : LipschitzOnWith K f (Icc a b))
    (hA : ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ f x ∈ A) :
    volume (Icc (f a) (f b) \ A) ≤ (K : ℝ≥0∞)*volume (Icc a b \ A) := by
  let E : Set ℝ := {x ∈ Icc a b | ¬(x ∈ A ↔ f x ∈ A)}
  have hE : volume E=0 := measure_mono_null (fun _ h => h.2) (ae_iff.mp hA)
  have hEi : volume (f '' E)=0 := by
    have h := line_lipschitzOn_image_bound (hK.mono (show E ⊆ Icc a b from fun _ h => h.1))
    rw [hE,mul_zero] at h
    exact le_antisymm h bot_le
  have hsub : Icc (f a) (f b) \ A ⊆ f '' (Icc a b \ A) ∪ f '' E := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := (hc.image_Icc_of_monotoneOn hab hm ▸ hy.1 : y ∈ f '' Icc a b)
    by_cases hxA : x ∈ A
    · right
      exact ⟨x,⟨hx,fun h => hy.2 (hxy ▸ h.mp hxA)⟩,hxy⟩
    · exact Or.inl ⟨x,⟨hx,hxA⟩,hxy⟩
  calc
    volume (Icc (f a) (f b) \ A) ≤ volume (f '' (Icc a b \ A) ∪ f '' E) := measure_mono hsub
    _ ≤ volume (f '' (Icc a b \ A))+volume (f '' E) := measure_union_le _ _
    _ = volume (f '' (Icc a b \ A)) := by rw [hEi,add_zero]
    _ ≤ (K : ℝ≥0∞)*volume (Icc a b \ A) := line_lipschitzOn_image_bound (hK.mono sdiff_subset)
lemma derivative_ratio_lipschitzOn {f D : ℝ → ℝ} {a b R : ℝ} (hab : a < b)
    (hd : ∀ x, HasDerivAt f (D x) x) (hp : ∀ x, 0 < D x) (hR : 0 ≤ R)
    (hratio : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, D x ≤ R*D y) :
    LipschitzOnWith (Real.toNNReal (R*((f b-f a)/(b-a)))) f (Icc a b) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f D hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x _ => (hd x).differentiableAt)
  intro x hx
  rw [(hd x).deriv]
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (by rw [← he]; exact mul_nonneg hR (hp z).le),coe_nnnorm,Real.norm_eq_abs,abs_of_pos (hp x)]
  rw [← he]
  exact hratio x hx z ⟨hz.1.le,hz.2.le⟩
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma line_volume_preimage_bound {F : ℝ → ℝ} {s : Set (ℝ)} {K : ℝ≥0}
    (hF : AntilipschitzWith K (s.domRestrict F)) (A : Set (ℝ)) :
    volume (F ⁻¹' A ∩ s) ≤ (K : ENNReal) * volume A := by
  have he : Subtype.val '' ((s.domRestrict F) ⁻¹' A) = F ⁻¹' A ∩ s := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩; exact ⟨hq,q.2⟩
    · rintro ⟨hp,hs⟩; exact ⟨⟨p,hs⟩,hp,rfl⟩
  have hi := (isometry_subtype_coe : Isometry (Subtype.val : s → ℝ)).hausdorffMeasure_image
    (Or.inl (by norm_num : (0 : ℝ)≤1)) ((s.domRestrict F) ⁻¹' A)
  have ha := hF.hausdorffMeasure_preimage_le (by norm_num : (0 : ℝ)≤1) A
  rw [he,hausdorffMeasure_real] at hi
  rw [← hi,hausdorffMeasure_real,ENNReal.rpow_one] at ha
  exact ha
lemma line_map_restrict_volume_le {F : ℝ → ℝ} (hm : Measurable F)
    {s B : Set (ℝ)} (_hB : MeasurableSet B) {K : ℝ≥0}
    (hF : AntilipschitzWith K (s.domRestrict F)) (himage : MapsTo F s B) :
    (volume.restrict s).map F ≤ (K : ENNReal) • volume.restrict B := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),Measure.smul_apply,
    Measure.restrict_apply hA,smul_eq_mul]
  have he : F ⁻¹' A ∩ s = F ⁻¹' (A ∩ B) ∩ s := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1,himage hx.2⟩,hx.2⟩,fun hx => ⟨hx.1.1,hx.2⟩⟩
  rw [he]
  exact line_volume_preimage_bound hF (A ∩ B)
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal
namespace EuclideanFiveColor
variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [NormalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
omit [TopologicalSpace Y] [NormalSpace Y] [BorelSpace Y] in
lemma integrable_comp_of_map_le {T : X → Y} (hT : Measurable T) {C : ℝ≥0}
    (hmap : μ.map T ≤ (C : ENNReal) • ν) {f : Y → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => f (T x)) μ := by
  have hh := (hf.smul_measure (by simp : (C : ENNReal) ≠ ⊤)).mono_measure hmap
  exact (integrable_map_measure hh.aestronglyMeasurable hT.aemeasurable).mp hh
omit [TopologicalSpace Y] [NormalSpace Y] [BorelSpace Y] in
lemma integral_norm_comp_le {T : X → Y} (hT : Measurable T) {C : ℝ≥0}
    (hmap : μ.map T ≤ (C : ENNReal) • ν) {f : Y → ℝ} (hf : Integrable f ν) :
    (∫ x, ‖f (T x)‖ ∂μ) ≤ (C : ℝ)*(∫ y, ‖f y‖ ∂ν) := by
  have hh := (hf.smul_measure (by simp : (C : ENNReal) ≠ ⊤)).mono_measure hmap
  rw [← integral_map hT.aemeasurable hh.norm.aestronglyMeasurable]
  calc
    _ ≤ ∫ y, ‖f y‖ ∂((C : ENNReal) • ν) :=
      integral_mono_measure hmap (Eventually.of_forall fun y => norm_nonneg _) (hf.norm.smul_measure (by simp))
    _ = _ := by rw [integral_smul_measure]; simp
/-- L¹ continuity under measurable perturbations with a common bounded pushforward density. -/
lemma tendsto_integral_norm_comp_sub [IsFiniteMeasure μ] [ν.WeaklyRegular]
    {T : ℕ → X → Y} {S : X → Y} {C : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hS : Measurable S)
    (hmT : ∀ n, μ.map (T n) ≤ (C : ENNReal) • ν) (hmS : μ.map S ≤ (C : ENNReal) • ν)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 (S x)))
    {f : Y → ℝ} (hf : Integrable f ν) :
    Tendsto (fun n => ∫ x, ‖f (T n x)-f (S x)‖ ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε/(3*((C : ℝ)+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨g,hg,hgi⟩ := hf.exists_boundedContinuous_integral_sub_le hδ
  have hgT (n : ℕ) : Integrable (fun x => g (T n x)) μ :=
    integrable_comp_of_map_le (hT n) (hmT n) hgi
  have hgS : Integrable (fun x => g (S x)) μ := integrable_comp_of_map_le hS hmS hgi
  have hfT (n : ℕ) := integrable_comp_of_map_le (hT n) (hmT n) hf
  have hfS := integrable_comp_of_map_le hS hmS hf
  have hmid : Tendsto (fun n => ∫ x, ‖g (T n x)-g (S x)‖ ∂μ) atTop (𝓝 0) := by
    have hp := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => 2*‖g‖)
      (fun n => ((hgT n).sub hgS).norm.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (by linarith [g.norm_coe_le_norm (T n x),g.norm_coe_le_norm (S x)]))
      (ht.mono fun x hx => by
        have hh := (g.continuous.tendsto (S x)).comp hx
        simpa using (hh.sub tendsto_const_nhds).norm)
    simpa using hp
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hmid (ε/3) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have h1 : (∫ x, ‖f (T n x)-g (T n x)‖ ∂μ) ≤ (C : ℝ)*δ :=
    (integral_norm_comp_le (hT n) (hmT n) (hf.sub hgi)).trans (mul_le_mul_of_nonneg_left hg C.2)
  have h2 : (∫ x, ‖f (S x)-g (S x)‖ ∂μ) ≤ (C : ℝ)*δ :=
    (integral_norm_comp_le hS hmS (hf.sub hgi)).trans (mul_le_mul_of_nonneg_left hg C.2)
  have htri : (∫ x, ‖f (T n x)-f (S x)‖ ∂μ) ≤
      (∫ x, ‖f (T n x)-g (T n x)‖ ∂μ) + (∫ x, ‖g (T n x)-g (S x)‖ ∂μ) +
      (∫ x, ‖f (S x)-g (S x)‖ ∂μ) := by
    have ha : Integrable (fun x => ‖f (T n x)-g (T n x)‖) μ := ((hfT n).sub (hgT n)).norm
    have hb : Integrable (fun x => ‖g (T n x)-g (S x)‖) μ := ((hgT n).sub hgS).norm
    have hc : Integrable (fun x => ‖f (S x)-g (S x)‖) μ := (hfS.sub hgS).norm
    have hi := integral_mono ((hfT n).sub hfS).norm ((ha.add hb).add hc) (fun x => by
      simpa only [Pi.add_apply,Pi.sub_apply,← dist_eq_norm,dist_comm (g (S x))] using
        dist_triangle4 (f (T n x)) (g (T n x)) (g (S x)) (f (S x)))
    apply hi.trans_eq
    exact (integral_add (ha.add hb) hc).trans (congrArg (fun t => t + ∫ x, ‖f (S x)-g (S x)‖ ∂μ) (integral_add ha hb))
  have hδv : (C : ℝ)*δ ≤ ε/3 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<3*((C : ℝ)+1))).mpr
    nlinarith [C.2]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  have hm := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)] at hm
  linarith
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal
namespace EuclideanFiveColor
lemma tendsto_integral_norm_comp_sub_eventual {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [NormalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [ν.WeaklyRegular]
    {T : ℕ → X → Y} {S : X → Y} {C : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hS : Measurable S)
    (hmT : ∀ᶠ n in atTop, μ.map (T n) ≤ (C : ENNReal) • ν) (hmS : μ.map S ≤ (C : ENNReal) • ν)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 (S x)))
    {f : Y → ℝ} (hf : Integrable f ν) :
    Tendsto (fun n => ∫ x, ‖f (T n x)-f (S x)‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmT
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_integral_norm_comp_sub (T := fun n => T (n+N)) (C := C)
    (fun n => hT (n+N)) hS (fun n => hN _ (Nat.le_add_left N n)) hmS
  · exact ht.mono fun x hx => (tendsto_add_atTop_iff_nat N).mpr hx
  · exact hf
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace EuclideanFiveColor
lemma line_antilipschitz_qmp {S : ℝ → ℝ} (hS : Measurable S) {I : Set ℝ} {K : ℝ≥0}
    (hA : AntilipschitzWith K (I.domRestrict S)) :
    Measure.QuasiMeasurePreserving S (volume.restrict I) volume := by
  refine ⟨hS,?_⟩
  have hle := line_map_restrict_volume_le hS MeasurableSet.univ hA (mapsTo_univ S I)
  rw [Measure.restrict_univ] at hle
  exact Measure.absolutelyContinuous_of_le_smul hle
lemma line_indicator_pullback_L1 {T : ℕ → ℝ → ℝ} {S : ℝ → ℝ} {I B D : Set ℝ} {K : ℝ≥0}
    [IsFiniteMeasure (volume.restrict I)] [IsFiniteMeasure (volume.restrict B)]
    (hT : ∀ n, Measurable (T n)) (hS : Measurable S)
    (hB : IsCompact B) (hD : MeasurableSet D)
    (hAT : ∀ᶠ n in atTop, AntilipschitzWith K (I.domRestrict (T n)))
    (hAS : AntilipschitzWith K (I.domRestrict S))
    (hBT : ∀ᶠ n in atTop, MapsTo (T n) I B) (hBS : MapsTo S I B)
    (ht : ∀ᵐ x ∂volume.restrict I, Tendsto (fun n => T n x) atTop (𝓝 (S x))) :
    Tendsto (fun n => ∫ x in I, ‖D.indicator (fun _ => (1 : ℝ)) (T n x)-
      D.indicator (fun _ => (1 : ℝ)) (S x)‖) atTop (𝓝 0) := by
  have : (volume.restrict B).WeaklyRegular := Measure.WeaklyRegular.restrict_of_measure_ne_top hB.measure_lt_top.ne
  apply tendsto_integral_norm_comp_sub_eventual (ν := volume.restrict B) (C := K) hT hS
  · filter_upwards [hAT,hBT] with n ha hb
    exact line_map_restrict_volume_le (hT n) hB.measurableSet ha hb
  · exact line_map_restrict_volume_le hS hB.measurableSet hAS hBS
  · exact ht
  · exact (integrable_const (1 : ℝ)).indicator hD
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma deriv_lower_antilipschitz {f D : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (D x) x)
    (hp : ∀ x, (1/2 : ℝ) ≤ D x) : AntilipschitzWith 2 f := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
  have hm := mul_sub_le_image_sub_of_le_deriv (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; exact hp x) hxy
  have hmono : f x ≤ f y := le_of_sub_nonneg (by nlinarith)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy),
    abs_of_nonpos (sub_nonpos.mpr hmono)]
  norm_num
  linarith
lemma deriv_lower_qmp {f D : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (D x) x)
    (hp : ∀ x, (1/2 : ℝ) ≤ D x) : Measure.QuasiMeasurePreserving f volume volume := by
  have hA := (deriv_lower_antilipschitz hd hp).comp
    ((isometry_subtype_coe : Isometry (Subtype.val : {x : ℝ // x ∈ (univ : Set ℝ)} → ℝ)).antilipschitz)
  simpa only [Measure.restrict_univ] using
    (line_antilipschitz_qmp (I := univ) (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).measurable hA)
lemma iterComposition_invariant {f : ℕ → ℝ → ℝ} {A : Set ℝ}
    (hq : ∀ n, Measure.QuasiMeasurePreserving (f n) volume volume)
    (hA : ∀ n, ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ f n x ∈ A) (N : ℕ) :
    ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ iterComposition f N x ∈ A := by
  have hq' : ∀ n, Measure.QuasiMeasurePreserving (iterComposition f n) volume volume := by
    intro n
    induction n with
    | zero => exact Measure.QuasiMeasurePreserving.id _
    | succ n ih => exact (hq n).comp ih
  induction N with
  | zero => exact Filter.Eventually.of_forall (fun x => Iff.rfl)
  | succ N ih =>
    filter_upwards [ih,(hq' N).ae (hA N)] with x hx hxx
    exact hx.trans hxx
lemma expanding_interval_defect {ι : Type*} {F D : ι → ℝ → ℝ}
    {K : ℝ≥0} {e U L a b : ℝ} {A : Set ℝ}
    (hd : ∀ j x, HasDerivAt (F j) (D j x) x)
    (hp : ∀ j x, (1/2 : ℝ) ≤ D j x) (hup : ∀ j x, D j x ≤ U)
    (hK : ∀ j, LipschitzWith K (D j)) (hlarge : ∀ x, ∃ j, 1+e ≤ D j x)
    (he : 0 < e) (hKL : (K : ℝ)*L ≤ e) (hU : 0 ≤ U)
    (hinv : ∀ j, ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ F j x ∈ A)
    (hab : a < b) (hsmall : b-a < L) :
    ∃ a' b' : ℝ, L ≤ b'-a' ∧ b'-a' ≤ U*L ∧
      volume (Icc a' b' \ A) ≤ ENNReal.ofReal (Real.exp (4*(K : ℝ)*U*L/e)*U*L/(b-a))*
        volume (Icc a b \ A) := by
  obtain ⟨w,N,hN,hNu,hr⟩ := exists_expanding_word hd hp hup hK hlarge he hKL hU hab hsmall
  let f := fun n => F (w n)
  let G := iterComposition f N
  have hd' := iterComposition_hasDeriv (fun n x => hd (w n) x) N
  have hp' := iterDerivative_pos (f := f) (fun n x => lt_of_lt_of_le (by norm_num) (hp (w n) x)) N
  have hm := iterComposition_strictMono (fun n x => hd (w n) x)
    (fun n x => lt_of_lt_of_le (by norm_num) (hp (w n) x)) N
  have hLip := derivative_ratio_lipschitzOn hab hd' hp' (Real.exp_pos _).le hr
  have hAi := iterComposition_invariant (fun n => deriv_lower_qmp (hd (w n)) (hp (w n)))
    (fun n => hinv (w n)) N
  refine ⟨G a,G b,hN,hNu,?_⟩
  apply (interval_defect_image_bound hab.le
    (fun x _ => (hd' x).continuousAt.continuousWithinAt) (hm.monotone.monotoneOn _) hLip hAi).trans
  gcongr
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_left hNu (Real.exp_pos (4*(K : ℝ)*U*L/e)).le
  calc
    Real.exp (4*(K : ℝ)*U*L/e)*((G b-G a)/(b-a)) =
      (Real.exp (4*(K : ℝ)*U*L/e)*(G b-G a))/(b-a) := by ring
    _ ≤ Real.exp (4*(K : ℝ)*U*L/e)*U*L/(b-a) := by
      apply div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le
      simpa only [mul_assoc] using this
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma periodic_interval_defect {A : Set ℝ} {P : ℝ}
    (hper : ∀ (n : ℤ) x, x+(n : ℝ)*P ∈ A ↔ x ∈ A) (n : ℤ) (a b : ℝ) :
    volume (Icc (a-(n : ℝ)*P) (b-(n : ℝ)*P) \ A) = volume (Icc a b \ A) := by
  have he : Icc (a-(n : ℝ)*P) (b-(n : ℝ)*P) \ A =
      (fun x : ℝ => x+(n : ℝ)*P) ⁻¹' (Icc a b \ A) := by
    ext x
    simp only [mem_preimage,Set.mem_sdiff,mem_Icc,hper]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h₃⟩
  rw [he,measure_preimage_add_right]
lemma periodic_interval_normalize {A : Set ℝ} {P : ℝ} (hP : 0 < P)
    (hper : ∀ (n : ℤ) x, x+(n : ℝ)*P ∈ A ↔ x ∈ A) (a b : ℝ) :
    ∃ a' b' : ℝ, a' ∈ Icc 0 P ∧ b'-a'=b-a ∧
      volume (Icc a' b' \ A)=volume (Icc a b \ A) := by
  let n : ℤ := ⌊a/P⌋
  refine ⟨a-(n : ℝ)*P,b-(n : ℝ)*P,?_,by ring,periodic_interval_defect hper n a b⟩
  have h := Int.fract_div_mul_self_mem_Ico P a hP
  have he : Int.fract (a/P)*P=a-(n : ℝ)*P := by
    change (a/P-(⌊a/P⌋ : ℝ))*P=a-(⌊a/P⌋ : ℝ)*P
    field_simp
  rw [he] at h
  exact ⟨h.1,h.2.le⟩
lemma compact_almost_conull_interval {A : Set ℝ} {P L : ℝ}
    {a b : ℕ → ℝ} (hL : 0 < L) (ha : ∀ n, a n ∈ Icc 0 P)
    (hl : ∀ n, L ≤ b n-a n)
    (hdef : Tendsto (fun n => volume (Icc (a n) (b n) \ A)) atTop (𝓝 0)) :
    ∃ x y : ℝ, y-x=L/2 ∧ volume (Icc x y \ A)=0 := by
  obtain ⟨z,hz,φ,hφ,hzlim⟩ := isCompact_Icc.tendsto_subseq ha
  have he : ∀ᶠ n in atTop, Icc (z+L/4) (z+3*L/4) ⊆ Icc (a (φ n)) (b (φ n)) := by
    have hdist := (Metric.tendsto_nhds.mp hzlim) (L/4) (by positivity)
    filter_upwards [hdist] with n hn
    rw [Real.dist_eq,abs_lt] at hn
    dsimp only [Function.comp_apply] at hn
    intro x hx
    have hh := hl (φ n)
    constructor <;> linarith [hx.1,hx.2]
  have hle : ∀ᶠ n in atTop, volume (Icc (z+L/4) (z+3*L/4) \ A) ≤
      volume (Icc (a (φ n)) (b (φ n)) \ A) := he.mono (fun _ h => measure_mono (sdiff_subset_sdiff_left h))
  refine ⟨z+L/4,z+3*L/4,by ring,?_⟩
  exact le_antisymm (ge_of_tendsto (hdef.comp hφ.tendsto_atTop) hle) bot_le
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace EuclideanFiveColor
lemma exists_density_interval {A : Set ℝ} (hA : MeasurableSet A) (hpos : volume A ≠ 0)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ a b : ℝ, a < b ∧ b-a < L ∧
      volume (Icc a b \ A) ≤ ENNReal.ofReal ε*ENNReal.ofReal (b-a) := by
  have h := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hA.compl
  obtain ⟨x,hx,ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae h)
  have hx' : x ∉ Aᶜ := by simpa using hx
  simp only [indicator_of_notMem hx'] at ht
  have he : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hev := ht.eventually (gt_mem_nhds he)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < L/2 :=
    (eventually_lt_nhds (by positivity : (0 : ℝ)<L/2)).filter_mono nhdsWithin_le_nhds
  have hev' : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < L/2 ∧ volume (Aᶜ ∩ Metric.closedBall x r)/volume (Metric.closedBall x r)<ENNReal.ofReal ε := by
    filter_upwards [self_mem_nhdsWithin,hev,hsmall] with r hr hh hs
    exact ⟨hr,hs,hh⟩
  obtain ⟨r,hr,hs,hh⟩ := hev'.exists
  refine ⟨x-r,x+r,by linarith,by linarith,?_⟩
  rw [Real.closedBall_eq_Icc] at hh
  have heq : Aᶜ ∩ Icc (x-r) (x+r)=Icc (x-r) (x+r) \ A := by ext; simp [and_comm]
  rw [heq,Real.volume_Icc] at hh
  exact (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))) ENNReal.ofReal_ne_top).mp hh.le
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma expansion_almost_conull {ι : Type*} {F D : ι → ℝ → ℝ}
    {K : ℝ≥0} {e U L : ℝ} {A : Set ℝ}
    (hd : ∀ j x, HasDerivAt (F j) (D j x) x)
    (hp : ∀ j x, (1/2 : ℝ) ≤ D j x) (hup : ∀ j x, D j x ≤ U)
    (hK : ∀ j, LipschitzWith K (D j)) (hlarge : ∀ x, ∃ j, 1+e ≤ D j x)
    (he : 0 < e) (hKL : (K : ℝ)*L ≤ e) (hU : 0 < U) (hL : 0 < L)
    (hinv : ∀ j, ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ F j x ∈ A)
    (hA : MeasurableSet A) (hpos : volume A ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, L ≤ b-a ∧ volume (Icc a b \ A) ≤ ENNReal.ofReal ε := by
  let C := Real.exp (4*(K : ℝ)*U*L/e)*U*L
  have hC : 0 < C := mul_pos (mul_pos (Real.exp_pos _) hU) hL
  obtain ⟨a,b,hab,hsmall,hdef⟩ := exists_density_interval hA hpos hL (div_pos hε hC)
  obtain ⟨a',b',hl,_,hbound⟩ := expanding_interval_defect hd hp hup hK hlarge he hKL hU.le hinv hab hsmall
  refine ⟨a',b',hl,hbound.trans ?_⟩
  change ENNReal.ofReal (C/(b-a))*volume (Icc a b \ A) ≤ ENNReal.ofReal ε
  calc
    _ ≤ ENNReal.ofReal (C/(b-a))*(ENNReal.ofReal (ε/C)*ENNReal.ofReal (b-a)) :=
      mul_le_mul_right hdef _
    _ = ENNReal.ofReal ((C/(b-a))*((ε/C)*(b-a))) := by
      rw [← ENNReal.ofReal_mul (div_pos hε hC).le,← ENNReal.ofReal_mul (div_pos hC (sub_pos.mpr hab)).le]
    _ = ENNReal.ofReal ε := by congr 1; field_simp [hC.ne', (sub_pos.mpr hab).ne']
lemma expansion_conull_interval {ι : Type*} {F D : ι → ℝ → ℝ}
    {K : ℝ≥0} {e U L P : ℝ} {A : Set ℝ}
    (hd : ∀ j x, HasDerivAt (F j) (D j x) x)
    (hp : ∀ j x, (1/2 : ℝ) ≤ D j x) (hup : ∀ j x, D j x ≤ U)
    (hK : ∀ j, LipschitzWith K (D j)) (hlarge : ∀ x, ∃ j, 1+e ≤ D j x)
    (he : 0 < e) (hKL : (K : ℝ)*L ≤ e) (hU : 0 < U) (hL : 0 < L) (hP : 0 < P)
    (hinv : ∀ j, ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ F j x ∈ A)
    (hA : MeasurableSet A) (hpos : volume A ≠ 0)
    (hper : ∀ (n : ℤ) x, x+(n : ℝ)*P ∈ A ↔ x ∈ A) :
    ∃ a b : ℝ, b-a=L/2 ∧ volume (Icc a b \ A)=0 := by
  have hex : ∀ n : ℕ, ∃ a b : ℝ, a ∈ Icc 0 P ∧ L ≤ b-a ∧
      volume (Icc a b \ A) ≤ ENNReal.ofReal (1/((n : ℝ)+1)) := by
    intro n
    obtain ⟨a,b,hl,hdef⟩ := expansion_almost_conull hd hp hup hK hlarge he hKL hU hL hinv hA hpos
      (by positivity : (0 : ℝ)<1/((n : ℝ)+1))
    obtain ⟨a',b',ha',hlen,hdef'⟩ := periodic_interval_normalize hP hper a b
    exact ⟨a',b',ha',by rwa [hlen],hdef'.trans_le hdef⟩
  choose a b ha hl hdef using hex
  apply compact_almost_conull_interval hL ha hl
  have ht : Tendsto (fun n : ℕ => (1 : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
    (fun _ => zero_le) hdef
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma conull_extend_intervals {ι : Type*} {F : ι → ℝ → ℝ} {U : ℝ≥0}
    {e B a b : ℝ} {A : Set ℝ}
    (hLip : ∀ j, LipschitzWith U (F j)) (hmono : ∀ j, Monotone (F j))
    (hadvance : ∀ x, ∃ j, x+e ≤ F j x) (hdispl : ∀ j x, F j x ≤ x+B)
    (he : 0 < e) (hab : a ≤ b) (hB : B ≤ b-a)
    (hinv : ∀ j, ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ F j x ∈ A)
    (hnull : volume (Icc a b \ A)=0) (n : ℕ) :
    ∃ b' : ℝ, b+(n : ℝ)*e ≤ b' ∧ volume (Icc a b' \ A)=0 := by
  induction n with
  | zero => exact ⟨b,by simp,hnull⟩
  | succ n ih =>
    obtain ⟨b',hb',hnull'⟩ := ih
    obtain ⟨j,hj⟩ := hadvance b'
    have hb : b ≤ b' := le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) he.le)) hb'
    have hfa : F j a ≤ b' := (hdispl j a).trans (by linarith)
    have himage : volume (Icc (F j a) (F j b') \ A)=0 := by
      apply le_antisymm _ bot_le
      exact (interval_defect_image_bound (hab.trans hb) (hLip j).continuous.continuousOn
        ((hmono j).monotoneOn _) (hLip j).lipschitzOnWith (hinv j)).trans (by simp [hnull'])
    refine ⟨F j b',?_,?_⟩
    · push_cast
      nlinarith
    · apply measure_mono_null (t := (Icc a b' \ A) ∪ (Icc (F j a) (F j b') \ A))
      · intro x hx
        by_cases hxb : x ≤ b'
        · exact Or.inl ⟨⟨hx.1.1,hxb⟩,hx.2⟩
        · exact Or.inr ⟨⟨le_trans hfa (le_of_not_ge hxb),hx.1.2⟩,hx.2⟩
      · exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull',himage,add_zero])) bot_le
lemma conull_interval_alternation_false {A : Set ℝ} {a b κ : ℝ}
    (hκ : 0 < κ) (hab : κ < b-a) (hnull : volume (Icc a b \ A)=0)
    (halt : ∀ᵐ x : ℝ ∂volume, x+κ ∈ A ↔ x ∉ A) : False := by
  have hmem : ∀ᵐ x : ℝ ∂volume, x ∈ Icc a b → x ∈ A := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by
      simp only [Classical.not_imp] at hx
      exact hx) hnull
  have hmem' := (measurePreserving_add_right volume κ).quasiMeasurePreserving.ae hmem
  have hbad : ∀ᵐ x : ℝ ∂volume, x ∉ Icc a (b-κ) := by
    filter_upwards [hmem,hmem',halt] with x hx hx' ha hxin
    have hxa : x ∈ A := hx ⟨hxin.1,by linarith [hxin.2]⟩
    have hxka : x+κ ∈ A := hx' ⟨by linarith [hxin.1],by linarith [hxin.2]⟩
    exact (ha.mp hxka) hxa
  have hz : volume (Icc a (b-κ))=0 := by
    have hh := ae_iff.mp hbad
    convert hh using 2
    all_goals try with_reducible_and_instances rfl
    ext x
    simp only [mem_Icc,mem_ofPred_eq,not_not]
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at hz
  linarith
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_BinaryDynamics
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglePeriodPositive _root_.OAI.EuclideanFiveColor.instFactNeENNRealOfNatTop_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Set Filter Topology
namespace EuclideanFiveColor
lemma binaryQ_range {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    0 < binaryQ d t ∧ binaryQ d t < 4 ∧ 0 < 1-d*Real.cos t := by
  have hdc : |d*Real.cos t| ≤ |d| := by
    simpa only [abs_mul,mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg d)
  have hdc' := abs_le.mp hdc
  have hd' := abs_lt.mp hd
  dsimp [binaryQ]
  constructor
  · nlinarith [sq_nonneg d]
  constructor
  · nlinarith [sq_abs d,abs_nonneg d]
  · linarith
lemma binaryR_pos {d : ℝ} (hd : |d| < 1/2) (t : ℝ) : 0 < binaryR d t := by
  have h := binaryQ_range hd t
  unfold binaryR
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr h.1)) (Real.sqrt_pos.mpr (by linarith [h.2.1]))
lemma binary_arctan_identity (d t : ℝ) :
    (1-d*Real.cos t)^2+(d*Real.sin t)^2=binaryQ d t := by
  have h := Real.sin_sq_add_cos_sq t
  dsimp [binaryQ]
  nlinarith [sq_nonneg d]
lemma binary_arctan_recip {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    1/(1+(d*Real.sin t/(1-d*Real.cos t))^2)/(1-d*Real.cos t)^2=1/binaryQ d t := by
  have hq := binaryQ_range hd t
  have hi := binary_arctan_identity d t
  field_simp [hq.1.ne',hq.2.2.ne']
  simp only [mul_pow] at hi
  rw [hi,div_self hq.1.ne']
lemma binaryCircleMap_hasDeriv_t {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    HasDerivAt (binaryCircleMap d) (1+d*binaryB d t) t := by
  have hq := binaryQ_range hd t
  have hsq := Real.sq_sqrt hq.1.le
  have hs : 0 < Real.sqrt (binaryQ d t) := Real.sqrt_pos.mpr hq.1
  have hc : Real.sqrt (binaryQ d t)/2 ≠ -1 := by linarith
  have hc' : Real.sqrt (binaryQ d t)/2 ≠ 1 := by intro h; nlinarith [hq.2.1]
  have hqd : HasDerivAt (binaryQ d) (2*d*Real.sin t) t := by
    convert (((Real.hasDerivAt_cos t).const_mul (2*d)).const_sub 1).add_const (d^2) using 1 <;>
      first | rfl | ring
  have hat := (((Real.hasDerivAt_sin t).const_mul d).div
    (((Real.hasDerivAt_cos t).const_mul d).const_sub 1) hq.2.2.ne').arctan
  have hac := (Real.hasDerivAt_arccos hc hc').comp t ((hqd.sqrt hq.1.ne').div_const 2)
  have hh := (((hasDerivAt_id t).add_const (Real.pi/3)).add hat).sub hac
  change HasDerivAt (binaryCircleMap d) _ t at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  dsimp [binaryB,binaryR]
  have hss : 1-(Real.sqrt (binaryQ d t)/2)^2=1-binaryQ d t/4 := by nlinarith [hsq]
  rw [hss]
  have hrec := binary_arctan_recip hd t
  have hnum : d*Real.cos t*(1-d*Real.cos t)-d*Real.sin t*-(d*-Real.sin t)=
      d*(Real.cos t-d) := by linear_combination -d^2*(Real.sin_sq_add_cos_sq t)
  rw [hnum]
  have hrearr : 1/(1+(d*Real.sin t/(1-d*Real.cos t))^2)*
      (d*(Real.cos t-d)/(1-d*Real.cos t)^2) = d*(Real.cos t-d)/binaryQ d t := by
    calc
      _ = (1/(1+(d*Real.sin t/(1-d*Real.cos t))^2)/(1-d*Real.cos t)^2)*(d*(Real.cos t-d)) := by ring
      _ = d*(Real.cos t-d)/binaryQ d t := by rw [hrec]; ring
  rw [hrearr]
  ring
lemma binaryCircleMap_hasDeriv_d {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    HasDerivAt (fun s => binaryCircleMap s t) (binaryM d t) d := by
  have hq := binaryQ_range hd t
  have hsq := Real.sq_sqrt hq.1.le
  have hs : 0 < Real.sqrt (binaryQ d t) := Real.sqrt_pos.mpr hq.1
  have hc : Real.sqrt (binaryQ d t)/2 ≠ -1 := by linarith
  have hc' : Real.sqrt (binaryQ d t)/2 ≠ 1 := by intro h; nlinarith [hq.2.1]
  have hqd : HasDerivAt (fun s => binaryQ s t) (2*(d-Real.cos t)) d := by
    convert (((hasDerivAt_id d).mul_const (2*Real.cos t)).const_sub 1).add ((hasDerivAt_id d).pow 2) using 1 <;>
      first | rfl | (funext s; dsimp only [binaryQ,Pi.add_apply,Pi.pow_apply,id_eq]; ring) |
        (try dsimp only [id_eq]; ring)
  have hat := (((hasDerivAt_id d).mul_const (Real.sin t)).div
    (((hasDerivAt_id d).mul_const (Real.cos t)).const_sub 1) hq.2.2.ne').arctan
  have hac := (Real.hasDerivAt_arccos hc hc').comp d ((hqd.sqrt hq.1.ne').div_const 2)
  have hh := (hat.const_add (t+Real.pi/3)).sub hac
  change HasDerivAt (fun s => binaryCircleMap s t) _ d at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  dsimp [binaryM,binaryR]
  have hss : 1-(Real.sqrt (binaryQ d t)/2)^2=1-binaryQ d t/4 := by nlinarith [hsq]
  rw [hss]
  have hrec := binary_arctan_recip hd t
  simp only [one_mul]
  have hnum : Real.sin t*(1-d*Real.cos t)-d*Real.sin t*-(Real.cos t)=Real.sin t := by ring
  rw [hnum]
  have hrearr : 1/(1+(d*Real.sin t/(1-d*Real.cos t))^2)*
      (Real.sin t/(1-d*Real.cos t)^2) = Real.sin t/binaryQ d t := by
    calc
      _ = (1/(1+(d*Real.sin t/(1-d*Real.cos t))^2)/(1-d*Real.cos t)^2)*Real.sin t := by ring
      _ = Real.sin t/binaryQ d t := by rw [hrec]; ring
  rw [hrearr]
  ring
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology
namespace EuclideanFiveColor
lemma periodic_reduce_to_period {P : ℝ} (hP : 0 < P) (t : ℝ) :
    ∃ u ∈ Icc 0 P, ∃ n : ℤ, t=u+(n : ℝ)*P := by
  refine ⟨Int.fract (t/P)*P,?_,⌊t/P⌋,?_⟩
  · exact ⟨(Int.fract_div_mul_self_mem_Ico P t hP).1,(Int.fract_div_mul_self_mem_Ico P t hP).2.le⟩
  · simpa only [zsmul_eq_mul] using (Int.fract_div_mul_self_add_zsmul_eq P t hP.ne').symm
lemma compact_periodic_uniform {g : ℝ → ℝ → ℝ} {a P : ℝ} (ha : 0 < a) (hP : 0 < P)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (-a) a ×ˢ Icc 0 P))
    (hper : ∀ d, Function.Periodic (g d) P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ a ∧ ∀ d, |d| < δ → ∀ t, |g d t-g 0 t| < ε := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  obtain ⟨δ,hδ,hδg⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min a δ,lt_min ha hδ,min_le_left _ _,?_⟩
  intro d hd t
  obtain ⟨u,hu,n,rfl⟩ := periodic_reduce_to_period hP t
  have hper' : ∀ d, g d (u+(n : ℝ)*P)=g d u := fun d => by
    simpa only [zsmul_eq_mul] using (hper d).int_mul n u
  rw [hper' d,hper' 0]
  have hda := abs_lt.mp (lt_of_lt_of_le hd (min_le_left _ _))
  have hh := hδg (d,u) ⟨⟨hda.1.le,hda.2.le⟩,hu⟩ (0,u) ⟨⟨by linarith,ha.le⟩,hu⟩
  rw [Prod.dist_eq,dist_self,dist_zero_right,max_eq_left (norm_nonneg d)] at hh
  exact hh (lt_of_lt_of_le hd (min_le_right _ _))
lemma compact_periodic_bounded {g : ℝ → ℝ → ℝ} {a P : ℝ} (_ha : 0 ≤ a) (hP : 0 < P)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (-a) a ×ˢ Icc 0 P))
    (hper : ∀ d, |d| ≤ a → Function.Periodic (g d) P) :
    ∃ C > 0, ∀ d, |d| ≤ a → ∀ t, |g d t| ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hg).isBounded |>.exists_pos_norm_le
  refine ⟨C,hC.1,?_⟩
  intro d hd t
  obtain ⟨u,hu,n,rfl⟩ := periodic_reduce_to_period hP t
  have he : g d (u+(n : ℝ)*P)=g d u := by
    simpa only [zsmul_eq_mul] using (hper d hd).int_mul n u
  rw [he]
  exact hC.2 _ ⟨(d,u),⟨abs_le.mp hd,hu⟩,rfl⟩
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology
namespace EuclideanFiveColor
lemma binaryQ_contDiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => binaryQ p.1 p.2) := by
  unfold binaryQ
  fun_prop
lemma binaryB_contDiffAt {p : ℝ × ℝ} (hp : |p.1| < 1/2) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => binaryB q.1 q.2) p := by
  have hq := binaryQ_range hp p.2
  have hr := binaryR_pos hp p.2
  have hs := Real.sqrt_pos.mpr hq.1
  have hs' : 0 < 1-binaryQ p.1 p.2/4 := by linarith [hq.2.1]
  have hQ := binaryQ_contDiff.contDiffAt (x := p)
  have hR : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => binaryR q.1 q.2) p := by
    unfold binaryR
    fun_prop (disch := first | exact hq.1.ne' | exact hs'.ne')
  unfold binaryB
  exact ((contDiffAt_snd.cos.sub contDiffAt_fst).div hQ hq.1.ne').add
    (contDiffAt_snd.sin.div hR hr.ne')
lemma binaryM_contDiffAt {p : ℝ × ℝ} (hp : |p.1| < 1/2) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => binaryM q.1 q.2) p := by
  have hq := binaryQ_range hp p.2
  have hr := binaryR_pos hp p.2
  have hs := Real.sqrt_pos.mpr hq.1
  have hs' : 0 < 1-binaryQ p.1 p.2/4 := by linarith [hq.2.1]
  have hQ := binaryQ_contDiff.contDiffAt (x := p)
  have hR : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => binaryR q.1 q.2) p := by
    unfold binaryR
    fun_prop (disch := first | exact hq.1.ne' | exact hs'.ne')
  unfold binaryM
  exact (contDiffAt_snd.sin.div hQ hq.1.ne').add
    ((contDiffAt_fst.sub contDiffAt_snd.cos).div hR hr.ne')
lemma binaryB_periodic (d : ℝ) : Function.Periodic (binaryB d) (2*Real.pi) := by
  intro t
  simp only [binaryB,binaryQ,binaryR,Real.cos_add_two_pi,Real.sin_add_two_pi]
lemma binaryM_periodic (d : ℝ) : Function.Periodic (binaryM d) (2*Real.pi) := by
  intro t
  simp only [binaryM,binaryQ,binaryR,Real.cos_add_two_pi,Real.sin_add_two_pi]
lemma binaryE_continuousAt {p : ℝ × ℝ} (hp : |p.1| < 1/2) :
    ContinuousAt (fun q : ℝ × ℝ => binaryE q.1 q.2) p := by
  exact ((binaryB_contDiffAt hp).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
lemma binaryB_hasDeriv_t {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    HasDerivAt (binaryB d) (binaryE d t) t := by
  have h := (binaryB_contDiffAt (p := (d,t)) hd).differentiableAt (by norm_num)
  convert h.hasFDerivAt.comp t ((hasFDerivAt_const d t).prodMk (hasFDerivAt_id t)) |>.hasDerivAt using 1 <;> rfl
lemma binaryE_periodic (d : ℝ) (hd : |d| < 1/2) : Function.Periodic (binaryE d) (2*Real.pi) := by
  intro t
  have h := (binaryB_hasDeriv_t hd (t+2*Real.pi)).comp t ((hasDerivAt_id t).add_const (2*Real.pi))
  simp only [mul_one] at h
  have he : (fun s => binaryB d (s+2*Real.pi))=binaryB d := funext (binaryB_periodic d)
  change HasDerivAt (fun s => binaryB d (s+2*Real.pi)) _ t at h
  rw [he] at h
  exact h.unique (binaryB_hasDeriv_t hd t)
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology
namespace EuclideanFiveColor
lemma binary_uniform_controls {ε : ℝ} (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ 0 < C ∧
    (∀ d, |d| < δ → ∀ t, |binaryB d t-binaryB 0 t| < ε ∧
       |binaryM d t-binaryM 0 t| < ε) ∧
    (∀ d, |d| ≤ δ → ∀ t, |binaryB d t| ≤ C ∧ |binaryM d t| ≤ C ∧ |binaryE d t| ≤ C) := by
  have hB : ContinuousOn (fun p : ℝ × ℝ => binaryB p.1 p.2)
      (Icc (-(1/4)) (1/4) ×ˢ Icc 0 (2*Real.pi)) := by
    intro p hp
    exact (binaryB_contDiffAt (by rw [abs_lt]; constructor <;> linarith [hp.1.1,hp.1.2])).continuousAt.continuousWithinAt
  have hM : ContinuousOn (fun p : ℝ × ℝ => binaryM p.1 p.2)
      (Icc (-(1/4)) (1/4) ×ˢ Icc 0 (2*Real.pi)) := by
    intro p hp
    exact (binaryM_contDiffAt (by rw [abs_lt]; constructor <;> linarith [hp.1.1,hp.1.2])).continuousAt.continuousWithinAt
  have hE : ContinuousOn (fun p : ℝ × ℝ => binaryE p.1 p.2)
      (Icc (-(1/4)) (1/4) ×ˢ Icc 0 (2*Real.pi)) := by
    intro p hp
    exact (binaryE_continuousAt (by rw [abs_lt]; constructor <;> linarith [hp.1.1,hp.1.2])).continuousWithinAt
  have hP : 0 < 2*Real.pi := by positivity
  obtain ⟨δB,hδB,hδBa,hδBg⟩ := compact_periodic_uniform (by norm_num : (0:ℝ)<1/4) hP hB binaryB_periodic hε
  obtain ⟨δM,hδM,hδMa,hδMg⟩ := compact_periodic_uniform (by norm_num : (0:ℝ)<1/4) hP hM binaryM_periodic hε
  obtain ⟨CB,hCB,hCBg⟩ := compact_periodic_bounded (by norm_num : (0:ℝ)≤1/4) hP hB (fun d _ => binaryB_periodic d)
  obtain ⟨CM,hCM,hCMg⟩ := compact_periodic_bounded (by norm_num : (0:ℝ)≤1/4) hP hM (fun d _ => binaryM_periodic d)
  obtain ⟨CE,hCE,hCEg⟩ := compact_periodic_bounded (by norm_num : (0:ℝ)≤1/4) hP hE
    (fun d hd => binaryE_periodic d (by linarith))
  refine ⟨min δB δM,CB+CM+CE,lt_min hδB hδM,(min_le_left _ _).trans hδBa,by positivity,?_,?_⟩
  · intro d hd t
    exact ⟨hδBg d (hd.trans_le (min_le_left _ _)) t,hδMg d (hd.trans_le (min_le_right _ _)) t⟩
  · intro d hd t
    have hda := hd.trans ((min_le_left δB δM).trans hδBa)
    exact ⟨(hCBg d hda t).trans (by linarith),(hCMg d hda t).trans (by linarith),(hCEg d hda t).trans (by linarith)⟩
lemma binaryCircleMap_zero (t : ℝ) : binaryCircleMap 0 t=t := by
  have h : Real.arccos (1/2) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three,Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  simp only [binaryCircleMap,binaryQ,mul_zero,zero_mul,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.sqrt_one,one_div,zero_div,Real.arctan_zero]
  rw [← one_div,h]
  ring
lemma binaryCircleMap_displacement {d δ C : ℝ} (hd : 0 ≤ d) (hδ : δ < 1/2) (hdδ : d ≤ δ)
    (hM : ∀ s, |s| ≤ δ → ∀ t, |binaryM s t| ≤ C) (t : ℝ) :
    |binaryCircleMap d t-t| ≤ C*d := by
  have hh : ∀ s ∈ Icc 0 d, HasDerivWithinAt (fun s => binaryCircleMap s t) (binaryM s t) (Icc 0 d) s := by
    intro s hs
    exact (binaryCircleMap_hasDeriv_d (lt_of_le_of_lt (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hdδ) hδ) t).hasDerivWithinAt
  have h := (convex_Icc (0:ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le hh
    (fun s hs => hM s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hdδ) t) (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd)
  simpa only [binaryCircleMap_zero,Real.norm_eq_abs,sub_zero,abs_of_nonneg hd] using h
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology
namespace EuclideanFiveColor
lemma binaryR_zero (t : ℝ) : binaryR 0 t=Real.sqrt 3 := by
  simp only [binaryR,binaryQ,mul_zero,zero_mul,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.sqrt_one,mul_one]
  have h : (1:ℝ)-1/4=3/(2^2) := by norm_num
  rw [h,Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num)]
  ring
lemma binaryB_zero (t : ℝ) : binaryB 0 t=Real.cos t+Real.sin t/Real.sqrt 3 := by
  simp [binaryB,binaryQ,binaryR_zero]
lemma binaryM_zero (t : ℝ) : binaryM 0 t=Real.sin t-Real.cos t/Real.sqrt 3 := by
  simp [binaryM,binaryQ,binaryR_zero,sub_eq_add_neg,neg_div]
lemma binaryB_zero_shift (t : ℝ) : binaryB 0 (t+Real.pi/3)=Real.cos t-Real.sin t/Real.sqrt 3 := by
  rw [binaryB_zero,Real.cos_add,Real.sin_add,Real.cos_pi_div_three,Real.sin_pi_div_three]
  have hr : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  field_simp
  linear_combination -Real.sin t*hs
lemma binaryM_zero_shift (t : ℝ) : binaryM 0 (t+Real.pi/3)=Real.sin t+Real.cos t/Real.sqrt 3 := by
  rw [binaryM_zero,Real.cos_add,Real.sin_add,Real.cos_pi_div_three,Real.sin_pi_div_three]
  have hr : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  field_simp
  linear_combination Real.cos t*hs
lemma trig_two_large {c s : ℝ} (hcs : c^2+s^2=1) :
    1/4 ≤ |c+s/Real.sqrt 3| ∨ 1/4 ≤ |c-s/Real.sqrt 3| := by
  by_contra h
  push Not at h
  have h1 := abs_lt.mp h.1
  have h2 := abs_lt.mp h.2
  have hc : |c| < 1/4 := by rw [abs_lt]; constructor <;> linarith
  have hq : |s/Real.sqrt 3| < 1/4 := by rw [abs_lt]; constructor <;> linarith
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  rw [abs_div,abs_of_pos hr,div_lt_iff₀ hr] at hq
  have hs : |s| < 1/2 := by linarith
  have hc2 : c^2 < (1/4 : ℝ)^2 := by nlinarith [sq_abs c,abs_nonneg c]
  have hs2 : s^2 < (1/2 : ℝ)^2 := by nlinarith [sq_abs s,abs_nonneg s]
  nlinarith
lemma sign_shift_large {g : ℝ → ℝ} (hg : ∀ t, g (t+Real.pi) = -g t)
    {t r : ℝ} (hr : r ≤ |g t|) : r ≤ g t ∨ r ≤ g (t+Real.pi) := by
  rw [hg]
  rcases le_total 0 (g t) with h|h
  · exact Or.inl (by simpa only [abs_of_nonneg h] using hr)
  · exact Or.inr (by simpa only [abs_of_nonpos h] using hr)
lemma binaryB_zero_large (t : ℝ) : ∃ n : ℕ, 1/4 ≤ binaryB 0 (t+(n : ℝ)*(Real.pi/3)) := by
  have hg : ∀ u, binaryB 0 (u+Real.pi) = -binaryB 0 u := by
    intro u
    simp only [binaryB_zero,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have hh := trig_two_large (Real.cos_sq_add_sin_sq t)
  rw [← binaryB_zero,← binaryB_zero_shift] at hh
  rcases hh with h|h
  · rcases sign_shift_large hg h with h|h
    · exact ⟨0,by simpa using h⟩
    · refine ⟨3,?_⟩
      convert h using 2; norm_num; ring
  · rcases sign_shift_large hg h with h|h
    · exact ⟨1,by simpa using h⟩
    · refine ⟨4,?_⟩
      convert h using 2; norm_num; ring
lemma binaryM_zero_large (t : ℝ) : ∃ n : ℕ, 1/4 ≤ binaryM 0 (t+(n : ℝ)*(Real.pi/3)) := by
  have hg : ∀ u, binaryM 0 (u+Real.pi) = -binaryM 0 u := by
    intro u
    simp only [binaryM_zero,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have hh := trig_two_large (Real.sin_sq_add_cos_sq t)
  rw [← binaryM_zero_shift,← binaryM_zero] at hh
  rcases hh with h|h
  · rcases sign_shift_large hg h with h|h
    · exact ⟨1,by simpa using h⟩
    · refine ⟨4,?_⟩
      convert h using 2; norm_num; ring
  · rcases sign_shift_large hg h with h|h
    · exact ⟨0,by simpa using h⟩
    · refine ⟨3,?_⟩
      convert h using 2; norm_num; ring
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma expansion_alternation_false {ι : Type*} {F D : ι → ℝ → ℝ}
    {K : ℝ≥0} {e U L P B κ : ℝ} {A : Set ℝ}
    (hd : ∀ j x, HasDerivAt (F j) (D j x) x)
    (hp : ∀ j x, (1/2 : ℝ) ≤ D j x) (hup : ∀ j x, D j x ≤ U)
    (hK : ∀ j, LipschitzWith K (D j)) (hlarge : ∀ x, ∃ j, 1+e ≤ D j x)
    (hadvance : ∀ x, ∃ j, x+e ≤ F j x) (hdispl : ∀ j x, F j x ≤ x+B)
    (he : 0 < e) (hKL : (K : ℝ)*L ≤ e) (hU : 0 < U) (hL : 0 < L) (hP : 0 < P)
    (hB : B ≤ L/2) (hκ : 0 < κ)
    (hinv : ∀ j, ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ F j x ∈ A)
    (hA : MeasurableSet A)
    (hper : ∀ (n : ℤ) x, x+(n : ℝ)*P ∈ A ↔ x ∈ A)
    (halt : ∀ᵐ x : ℝ ∂volume, x+κ ∈ A ↔ x ∉ A) : False := by
  have hpos : volume A ≠ 0 := by
    intro hz
    have ha : ∀ᵐ x : ℝ ∂volume, x ∉ A := by
      rw [ae_iff]
      convert hz using 2
      all_goals try with_reducible_and_instances rfl
      ext x
      simp only [mem_ofPred_eq,not_not]
    have hf : ∀ᵐ x : ℝ ∂volume, False := by
      filter_upwards [ha,(measurePreserving_add_right volume κ).quasiMeasurePreserving.ae ha,halt] with x hx hx' hh
      exact hx' (hh.mpr hx)
    exact hf.exists.choose_spec
  obtain ⟨a,b,hlen,hnull⟩ := expansion_conull_interval hd hp hup hK hlarge he hKL hU hL hP hinv hA hpos hper
  have hLip : ∀ j, LipschitzWith (Real.toNNReal U) (F j) := by
    intro j
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd j x).differentiableAt)
    intro x
    rw [(hd j x).deriv]
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hU.le,coe_nnnorm,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (hp j x))]
    exact hup j x
  have hmono : ∀ j, Monotone (F j) := by
    intro j
    apply StrictMono.monotone
    apply strictMono_of_deriv_pos
    intro x
    rw [(hd j x).deriv]
    exact lt_of_lt_of_le (by norm_num) (hp j x)
  obtain ⟨n,hn⟩ := exists_nat_gt ((κ-(b-a))/e)
  have hnn : κ < b+(n : ℝ)*e-a := by
    have := (div_lt_iff₀ he).mp hn
    linarith
  obtain ⟨b',hb',hnull'⟩ := conull_extend_intervals hLip hmono hadvance hdispl he
    (by linarith) (hB.trans_eq hlen.symm) hinv hnull n
  exact conull_interval_alternation_false hκ (by linarith) hnull' halt
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma binaryConjugate_hasDeriv {d : ℝ} (hd : |d|<1/2) (n : ℕ) (t : ℝ) :
    HasDerivAt (binaryConjugate d n) (1+d*binaryB d (t+(n : ℝ)*(Real.pi/3))) t := by
  convert ((binaryCircleMap_hasDeriv_t hd (t+(n : ℝ)*(Real.pi/3))).comp t
    ((hasDerivAt_id t).add_const ((n : ℝ)*(Real.pi/3)))).sub_const ((n : ℝ)*(Real.pi/3)) using 1 <;> first | rfl | simp
lemma binaryCircleMap_advance {d δ : ℝ} (hd : 0 < d) (hδ : δ ≤ 1/4) (hdδ : d < δ)
    (hM : ∀ s, |s| < δ → ∀ t, |binaryM s t-binaryM 0 t| < 1/8)
    {t : ℝ} (ht : 1/4 ≤ binaryM 0 t) : t+d/8 ≤ binaryCircleMap d t := by
  have hh : ∀ s ∈ Icc 0 d, HasDerivAt (fun s => binaryCircleMap s t) (binaryM s t) s := by
    intro s hs
    exact binaryCircleMap_hasDeriv_d (by rw [abs_of_nonneg hs.1]; linarith [hs.2]) t
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun s => binaryCircleMap s t) (fun s => binaryM s t) hd
    (fun s hs => (hh s hs).continuousAt.continuousWithinAt) (fun s hs => hh s ⟨hs.1.le,hs.2.le⟩)
  have hms := (abs_lt.mp (hM s (by rw [abs_of_pos hs.1]; exact hs.2.trans hdδ) t)).1
  rw [binaryCircleMap_zero,sub_zero] at he
  have hl : 1/8 ≤ (binaryCircleMap d t-t)/d := by rw [← he]; linarith
  have := (le_div_iff₀ hd).mp hl
  linarith
lemma binary_dynamics_controls : ∃ δ > 0, ∀ d, 0 < d → d < δ →
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ C*d ≤ L/2 ∧
    (∀ (n : ℕ) t, (1/2 : ℝ) ≤ 1+d*binaryB d (t+(n : ℝ)*(Real.pi/3))) ∧
    (∀ (n : ℕ) t, 1+d*binaryB d (t+(n : ℝ)*(Real.pi/3)) ≤ 2) ∧
    (∀ n : ℕ, LipschitzWith (Real.toNNReal (d*C)) (fun t => 1+d*binaryB d (t+(n : ℝ)*(Real.pi/3)))) ∧
    (∀ t, ∃ n : ℕ, 1+d/8 ≤ 1+d*binaryB d (t+(n : ℝ)*(Real.pi/3))) ∧
    (∀ t, ∃ n : ℕ, t+d/8 ≤ binaryConjugate d n t) ∧
    (∀ (n : ℕ) t, binaryConjugate d n t ≤ t+C*d) ∧ d*C*L ≤ d/8 ∧ d < 1/2 := by
  obtain ⟨δ,C,hδ,hδa,hC,hclose,hbound⟩ := binary_uniform_controls (by norm_num : (0:ℝ)<1/8)
  let L := 1/(8*C)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min δ (min (1/(2*C)) (L/(2*C))),lt_min hδ (lt_min (by positivity) (by positivity)),?_⟩
  intro d hd hds
  have hdδ : d < δ := (lt_min_iff.mp hds).1
  have hda : d < 1/2 := by linarith
  have hdC : d*C < 1/2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp ((lt_min_iff.mp (lt_min_iff.mp hds).2).1)
    nlinarith
  have hdL : C*d ≤ L/2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp ((lt_min_iff.mp (lt_min_iff.mp hds).2).2)
    nlinarith
  have hbd := hbound d (by rw [abs_of_pos hd]; exact hdδ.le)
  have hdd : |d|<1/2 := by rwa [abs_of_pos hd]
  refine ⟨C,L,hC,hL,hdL,?_,?_,?_,?_,?_,?_,?_,hda⟩
  · intro n t
    have h := (abs_le.mp (hbd (t+(n : ℝ)*(Real.pi/3))).1).1
    nlinarith
  · intro n t
    have h := (abs_le.mp (hbd (t+(n : ℝ)*(Real.pi/3))).1).2
    nlinarith
  · intro n
    have hder : ∀ t, HasDerivAt (fun t => 1+d*binaryB d (t+(n : ℝ)*(Real.pi/3)))
        (d*binaryE d (t+(n : ℝ)*(Real.pi/3))) t := by
      intro t
      convert (((binaryB_hasDeriv_t hdd (t+(n : ℝ)*(Real.pi/3))).comp t
        ((hasDerivAt_id t).add_const ((n : ℝ)*(Real.pi/3)))).const_mul d).const_add 1 using 1 <;> first | rfl | simp
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hder t).differentiableAt)
    intro t
    rw [(hder t).deriv]
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity),coe_nnnorm,norm_mul,Real.norm_eq_abs,abs_of_pos hd,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbd _).2.2 hd.le
  · intro t
    obtain ⟨n,hn⟩ := binaryB_zero_large t
    refine ⟨n,?_⟩
    have hh := (abs_lt.mp (hclose d (by rwa [abs_of_pos hd]) (t+(n : ℝ)*(Real.pi/3))).1).1
    nlinarith
  · intro t
    obtain ⟨n,hn⟩ := binaryM_zero_large t
    refine ⟨n,?_⟩
    have hh := binaryCircleMap_advance hd hδa hdδ (fun s hs u => (hclose s hs u).2) hn
    dsimp only [binaryConjugate]
    linarith
  · intro n t
    have hh := binaryCircleMap_displacement hd.le (lt_of_le_of_lt hδa (by norm_num)) hdδ.le
      (fun s hs u => (hbound s hs u).2.1) (t+(n : ℝ)*(Real.pi/3))
    dsimp only [binaryConjugate]
    linarith [(abs_le.mp hh).2]
  · dsimp [L]
    field_simp
    norm_num
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
namespace EuclideanFiveColor
lemma binaryConjugate_step (d : ℝ) (n : ℕ) (x : ℝ) :
    binaryConjugate d n (x+Real.pi/3)=binaryConjugate d (n+1) x+Real.pi/3 := by
  unfold binaryConjugate
  push_cast
  have h : x+Real.pi/3+(n : ℝ)*(Real.pi/3)=x+((n : ℝ)+1)*(Real.pi/3) := by ring
  rw [h]
  ring
lemma binary_conjugates_invariant {d : ℝ} {A : Set ℝ}
    (hq : ∀ n : ℕ, Measure.QuasiMeasurePreserving (binaryConjugate d n) volume volume)
    (hF : ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ binaryCircleMap d x ∈ A)
    (halt : ∀ᵐ x : ℝ ∂volume, x+Real.pi/3 ∈ A ↔ x ∉ A) :
    ∀ n : ℕ, ∀ᵐ x : ℝ ∂volume, x ∈ A ↔ binaryConjugate d n x ∈ A := by
  intro n
  induction n with
  | zero => simpa only [binaryConjugate,Nat.cast_zero,zero_mul,add_zero,sub_zero] using hF
  | succ n ih =>
    have hshift := (measurePreserving_add_right volume (Real.pi/3)).quasiMeasurePreserving.ae ih
    filter_upwards [hshift,halt,(hq (n+1)).ae halt] with x hx ha hb
    rw [binaryConjugate_step] at hx
    exact not_iff_not.mp (ha.symm.trans (hx.trans hb))
lemma binary_alternating_invariant_false : ∃ δ > 0, ∀ d, 0 < d → d < δ →
    ∀ A : Set ℝ, MeasurableSet A →
    (∀ (n : ℤ) x, x+(n : ℝ)*(2*Real.pi) ∈ A ↔ x ∈ A) →
    (∀ᵐ x : ℝ ∂volume, x+Real.pi/3 ∈ A ↔ x ∉ A) →
    (∀ᵐ x : ℝ ∂volume, x ∈ A ↔ binaryCircleMap d x ∈ A) → False := by
  obtain ⟨δ,hδ,hctrl⟩ := binary_dynamics_controls
  refine ⟨δ,hδ,?_⟩
  intro d hd hdδ A hA hper halt hF
  obtain ⟨C,L,hC,hL,hB,hlo,hhi,hLip,hlarge,hadvance,hdispl,hKL,hda⟩ := hctrl d hd hdδ
  have hdd : |d|<1/2 := by rwa [abs_of_pos hd]
  have hder := fun n t => binaryConjugate_hasDeriv hdd n t
  have hinv := binary_conjugates_invariant (fun n => deriv_lower_qmp (hder n) (hlo n)) hF halt
  exact expansion_alternation_false hder hlo hhi hLip hlarge hadvance hdispl (by positivity)
    (by simpa only [Real.coe_toNNReal _ (mul_pos hd hC).le] using hKL) (by norm_num) hL
    (by positivity : 0<2*Real.pi) hB (by positivity : 0<Real.pi/3) hinv hA hper halt
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_CircleMaps
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglesNontrivial _root_.OAI.EuclideanFiveColor.angularMeasure_nullSingleton _root_.OAI.EuclideanFiveColor.instFactNeENNRealOfNatTop_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma circleSum_continuous (r : ℝ) : Continuous (circleSum r) :=
  continuous_iff_continuousAt.mpr fun p => (circleSum_strict r p).continuousAt
lemma circleSum_local_antilipschitz {r : ℝ} {p : RealPlane} (h : r*Real.sin (p.2-p.1) ≠ 0) :
    ∃ s : Set RealPlane, IsOpen s ∧ p ∈ s ∧ ∃ K : ℝ≥0, AntilipschitzWith K (s.domRestrict (circleSum r)) := by
  let L := circleSumDerivEquiv h
  have hd : HasStrictFDerivAt (circleSum r) (L : RealPlane →L[ℝ] RealPlane) p := circleSum_strict r p
  obtain ⟨s,hp,hs,ha⟩ := hd.approximates_deriv_on_open_nhds
  refine ⟨s,hs,hp,_,ha.antilipschitz ?_⟩
  right
  have hpos := L.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton RealPlane)
  exact half_lt_self (inv_pos.mpr hpos)
lemma realDirection_lipschitz : LipschitzWith 1 (fun t : ℝ => (Real.cos t,Real.sin t)) := by
  simpa using Real.lipschitzWith_cos.prodMk Real.lipschitzWith_sin
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
namespace EuclideanFiveColor
variable {t u : ℝ} (h : Real.sin (u-t) ≠ 0)
lemma circleInverse_measurable : Measurable (circleInverse h) := by
  classical
  exact (circleInverseHomeo h).continuousOn_invFun.measurable_piecewise continuous_const.continuousOn
    (circleInverseHomeo h).open_target.measurableSet
lemma circleInverse_eq {q : RealPlane} (hq : q ∈ (circleInverseHomeo h).target) :
    circleInverse h q=(circleInverseHomeo h).symm q := by simp [circleInverse,hq]
lemma circleInverse_at : circleInverse h (circleSum 1 (t,u))=(t,u) := by
  have hd : HasStrictFDerivAt (circleSum 1)
      (circleSumDerivEquiv (r := 1) (p := (t,u)) (by simpa only [one_mul] using h) : RealPlane →L[ℝ] RealPlane)
      (t,u) := circleSum_strict 1 (t,u)
  rw [circleInverse_eq h hd.image_mem_toOpenPartialHomeomorph_target]
  exact hd.localInverse_apply_image
lemma circleInverse_continuousAt {q : RealPlane} (hq : q ∈ (circleInverseHomeo h).target) :
    ContinuousAt (circleInverse h) q := by
  apply ((circleInverseHomeo h).continuousAt_symm hq).congr_of_eventuallyEq
  filter_upwards [(circleInverseHomeo h).open_target.mem_nhds hq] with y hy
  exact circleInverse_eq h hy
lemma circleInverse_strict : HasStrictFDerivAt (circleInverse h)
    ((circleSumDerivEquiv (r := 1) (p := (t,u)) (by simpa only [one_mul] using h)).symm : RealPlane →L[ℝ] RealPlane)
      (circleSum 1 (t,u)) := by
  have hd : HasStrictFDerivAt (circleSum 1)
      (circleSumDerivEquiv (r := 1) (p := (t,u)) (by simpa only [one_mul] using h) : RealPlane →L[ℝ] RealPlane)
      (t,u) := circleSum_strict 1 (t,u)
  apply hd.to_localInverse.congr_of_eventuallyEq
  filter_upwards [(circleInverseHomeo h).open_target.mem_nhds hd.image_mem_toOpenPartialHomeomorph_target] with q hq
  exact (circleInverse_eq h hq).symm
lemma circleInverse_right {q : RealPlane} (hq : q ∈ (circleInverseHomeo h).target) :
    circleSum 1 (circleInverse h q)=q := by
  rw [circleInverse_eq h hq]
  exact (circleInverseHomeo h).right_inv hq
lemma circleInverse_regular :
    ∀ᶠ q in 𝓝 (circleSum 1 (t,u)), Real.sin ((circleInverse h q).2-(circleInverse h q).1) ≠ 0 := by
  have hc := (Real.continuous_sin.continuousAt.comp
    ((circleInverse_strict h).continuousAt.snd.sub (circleInverse_strict h).continuousAt.fst))
  have hh : Real.sin ((circleInverse h (circleSum 1 (t,u))).2-(circleInverse h (circleSum 1 (t,u))).1) ≠ 0 := by
    rwa [circleInverse_at h]
  exact hc.eventually_ne hh
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology
open scoped NNReal
namespace EuclideanFiveColor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma triangular_injective (L : E × ℝ →L[ℝ] ℝ) (hc : L (0,1) ≠ 0) :
    Function.Injective ((ContinuousLinearMap.fst ℝ E ℝ).prod L) := by
  intro a b hab
  change (a.1,L a)=(b.1,L b) at hab
  have hab₁ := congrArg (fun q : E × ℝ => q.1) hab
  have hab₂ := congrArg (fun q : E × ℝ => q.2) hab
  dsimp only at hab₁ hab₂
  have he : a-b=(0,a.2-b.2) := Prod.ext (by simp [hab₁]) rfl
  have hz : L (0,a.2-b.2)=0 := by rw [← he,map_sub,hab₂,sub_self]
  have hm : L (0,a.2-b.2)=(a.2-b.2)*L (0,1) := by
    have h : (0,a.2-b.2)=(a.2-b.2) • ((0,1) : E × ℝ) := by ext <;> simp
    rw [h,map_smul,smul_eq_mul]
  rw [hm] at hz
  exact Prod.ext hab₁ (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc))
omit [CompleteSpace E] in
lemma triangular_surjective (L : E × ℝ →L[ℝ] ℝ) (hc : L (0,1) ≠ 0) :
    Function.Surjective ((ContinuousLinearMap.fst ℝ E ℝ).prod L) := by
  intro b
  refine ⟨(b.1,(b.2-L (b.1,0))/L (0,1)),Prod.ext rfl ?_⟩
  change L (b.1,(b.2-L (b.1,0))/L (0,1))=b.2
  have h (r : ℝ) : L (b.1,r)=L (b.1,0)+r*L (0,1) := by
    have he : (b.1,r)=(b.1,0)+r • ((0,1) : E × ℝ) := by ext <;> simp
    rw [he,map_add,map_smul,smul_eq_mul]
  rw [h,div_mul_cancel₀ _ hc]
  ring
/-- Joint strict differentiability and a nonzero fiber derivative give one inverse
Lipschitz bound simultaneously for every nearby parameter. -/
lemma strict_fiber_uniform_antilipschitz {S : E × ℝ → ℝ} {L : E × ℝ →L[ℝ] ℝ}
    {p : E} {t : ℝ} (hS : HasStrictFDerivAt S L (p,t)) (hc : L (0,1) ≠ 0) :
    ∃ P : Set E, ∃ I : Set ℝ, IsOpen P ∧ p ∈ P ∧ IsOpen I ∧ t ∈ I ∧
      ∃ K : ℝ≥0, ∀ q ∈ P, AntilipschitzWith K (I.domRestrict (fun u => S (q,u))) := by
  let T := (ContinuousLinearMap.fst ℝ E ℝ).prod L
  let H : E × ℝ → E × ℝ := fun q => (q.1,S q)
  let Q : (E × ℝ) ≃L[ℝ] (E × ℝ) := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr (triangular_injective L hc))
    (LinearMap.range_eq_top.mpr (triangular_surjective L hc))
  have hd : HasStrictFDerivAt H (Q : E × ℝ →L[ℝ] E × ℝ) (p,t) :=
    hasStrictFDerivAt_fst.prodMk hS
  obtain ⟨V,hpt,hVo,hA⟩ := hd.approximates_deriv_on_open_nhds
  have hK := hA.antilipschitz (Or.inr (half_lt_self (inv_pos.mpr
    (Q.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton (E × ℝ))))))
  obtain ⟨P,hP,I,hI,hsub⟩ := mem_nhds_prod_iff.mp (hVo.mem_nhds hpt)
  obtain ⟨P',hP'P,hP'o,hp⟩ := mem_nhds_iff.mp hP
  obtain ⟨I',hI'I,hI'o,ht⟩ := mem_nhds_iff.mp hI
  refine ⟨P',I',hP'o,hp,hI'o,ht,(‖(Q.symm : (E × ℝ) →L[ℝ] (E × ℝ))‖₊⁻¹ - ‖(Q.symm : (E × ℝ) →L[ℝ] (E × ℝ))‖₊⁻¹ / 2)⁻¹,?_⟩
  intro q hq
  apply AntilipschitzWith.of_le_mul_dist
  intro a b
  have ha : (q,a.1) ∈ V := hsub ⟨hP'P hq,hI'I a.2⟩
  have hb : (q,b.1) ∈ V := hsub ⟨hP'P hq,hI'I b.2⟩
  have h := hK.le_mul_dist ⟨(q,a.1),ha⟩ ⟨(q,b.1),hb⟩
  simpa only [Subtype.dist_eq,domRestrict,H,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)] using h
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set MeasureTheory
open scoped NNReal
namespace EuclideanFiveColor
lemma circleTarget_strict (q : CircleJet) : HasStrictFDerivAt circleTarget (circleTargetDeriv q) q := by
  have hc := (Real.hasStrictDerivAt_cos q.2).comp_hasStrictFDerivAt q jetAngle.hasStrictFDerivAt
  have hs := (Real.hasStrictDerivAt_sin q.2).comp_hasStrictFDerivAt q jetAngle.hasStrictFDerivAt
  exact jetCenter.hasStrictFDerivAt.add (jetRadius.hasStrictFDerivAt.smul (hc.prodMk hs))
lemma circleTarget_continuous : Continuous circleTarget :=
  continuous_iff_continuousAt.mpr fun q => (circleTarget_strict q).continuousAt
variable {t u : ℝ} (h : Real.sin (u-t) ≠ 0)
lemma circleEndpoint_measurable : Measurable (circleEndpoint h) :=
  measurable_fst.comp ((circleInverse_measurable h).comp circleTarget_continuous.measurable)
lemma circleEndpoint_strict {q : CircleJet} (he : circleTarget q=circleSum 1 (t,u)) :
    HasStrictFDerivAt (circleEndpoint h) (circleEndpointDeriv h q) q := by
  have hi := circleInverse_strict h
  rw [← he] at hi
  exact hasStrictFDerivAt_fst.comp q (hi.comp q (circleTarget_strict q))
lemma inverse_tangent_first_ne {a : ℝ} (ha : Real.sin (a-u) ≠ 0) :
    ((circleSumDerivEquiv (r := 1) (p := (t,u)) (by simpa only [one_mul] using h)).symm
      (-Real.sin a,Real.cos a)).1 ≠ 0 := by
  let L := circleSumDerivEquiv (r := 1) (p := (t,u)) (by simpa only [one_mul] using h)
  let q := L.symm (-Real.sin a,Real.cos a)
  intro hq
  have he : circleSumDeriv 1 (t,u) q=(-Real.sin a,Real.cos a) := L.apply_symm_apply _
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change q.1=0 at hq
  change 1*(-Real.sin t*q.1) + -Real.sin u*q.2 = -Real.sin a at h₁
  change 1*(Real.cos t*q.1) + Real.cos u*q.2 = Real.cos a at h₂
  simp only [hq,mul_zero,zero_add] at h₁ h₂
  apply ha
  rw [Real.sin_sub]
  linear_combination (Real.cos u)*h₁+(Real.sin u)*h₂
lemma circleEndpoint_fiber_ne {q : CircleJet} (hr : q.1.2=1) (ha : Real.sin (q.2-u) ≠ 0) :
    circleEndpointDeriv h q (0,1) ≠ 0 := by
  have he : circleTargetDeriv q (0,1)=(-Real.sin q.2,Real.cos q.2) := by
    simp [circleTargetDeriv,jetCenter,jetRadius,jetAngle,hr]
  change (((circleSumDerivEquiv (r := 1) (p := (t,u)) (by simpa only [one_mul] using h)).symm
    (circleTargetDeriv q (0,1))).1) ≠ 0
  rw [he]
  exact inverse_tangent_first_ne h ha
lemma circleEndpoint_uniform {p : CircleParameter} {a : ℝ}
    (he : circleTarget (p,a)=circleSum 1 (t,u)) (hr : p.2=1) (ha : Real.sin (a-u) ≠ 0) :
    ∃ P : Set CircleParameter, ∃ I : Set ℝ, IsOpen P ∧ p ∈ P ∧ IsOpen I ∧ a ∈ I ∧
      ∃ K : ℝ≥0, ∀ q ∈ P, AntilipschitzWith K (I.domRestrict (fun v => circleEndpoint h (q,v))) :=
  strict_fiber_uniform_antilipschitz (circleEndpoint_strict h he) (circleEndpoint_fiber_ne h hr ha)
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set MeasureTheory
open scoped NNReal
namespace EuclideanFiveColor
variable {t u : ℝ} (h : Real.sin (u-t) ≠ 0)
lemma circleEndpoint_good_neighborhood {p : CircleParameter} {a : ℝ}
    (he : circleTarget (p,a)=circleSum 1 (t,u)) (hr : p.2=1) (ha : Real.sin (a-u) ≠ 0) :
    ∃ P : Set CircleParameter, ∃ I : Set ℝ, IsOpen P ∧ p ∈ P ∧ IsOpen I ∧ a ∈ I ∧
      I ⊆ Ioc (a-Real.pi) (a-Real.pi+2*Real.pi) ∧
      ∃ K : ℝ≥0, (∀ q ∈ P, AntilipschitzWith K (I.domRestrict (fun v => circleEndpoint h (q,v)))) ∧
        ∀ q ∈ P, ∀ v ∈ I,
          circleTarget (q,v) ∈ (circleInverseHomeo h).target ∧
          Real.sin ((circleInverse h (circleTarget (q,v))).2-(circleInverse h (circleTarget (q,v))).1) ≠ 0 ∧
          circleEndpoint h (q,v) ∈ Metric.closedBall t 1 := by
  obtain ⟨P₀,I₀,hP₀,hp₀,hI₀,ha₀,K,hK⟩ := circleEndpoint_uniform h he hr ha
  have hc : ContinuousAt circleTarget (p,a) := circleTarget_continuous.continuousAt
  have hi := (circleEndpoint_strict h he).continuousAt
  have hs : ∀ᶠ w in 𝓝 (p,a), circleEndpoint h w ∈ Metric.ball t 1 := by
    have hb : Metric.ball t 1 ∈ 𝓝 (circleEndpoint h (p,a)) := by
      have ht : circleEndpoint h (p,a)=t := by simp [circleEndpoint,he,circleInverse_at]
      rw [ht]
      exact Metric.ball_mem_nhds _ (by norm_num)
    exact hi hb
  have ht : ∀ᶠ w in 𝓝 (p,a), circleTarget w ∈ (circleInverseHomeo h).target := by
    apply hc
    rw [he]
    exact (circleInverseHomeo h).open_target.mem_nhds
      ((show HasStrictFDerivAt (circleSum 1)
        (circleSumDerivEquiv (r := 1) (p := (t,u)) (by simpa only [one_mul] using h) : RealPlane →L[ℝ] RealPlane)
        (t,u) from circleSum_strict 1 (t,u)).image_mem_toOpenPartialHomeomorph_target)
  have hn : ∀ᶠ w in 𝓝 (p,a), Real.sin ((circleInverse h (circleTarget w)).2-(circleInverse h (circleTarget w)).1) ≠ 0 := by
    exact hc.eventually (by simpa only [he] using circleInverse_regular h)
  obtain ⟨P₁,hP₁,I₁,hI₁,hsub⟩ := mem_nhds_prod_iff.mp (ht.and (hn.and hs))
  obtain ⟨P₂,hP₂,hP₂o,hp₂⟩ := mem_nhds_iff.mp hP₁
  obtain ⟨I₂,hI₂,hI₂o,ha₂⟩ := mem_nhds_iff.mp hI₁
  let P := P₀ ∩ P₂
  let I := I₀ ∩ I₂ ∩ Ioo (a-Real.pi) (a+Real.pi)
  refine ⟨P,I,hP₀.inter hP₂o,⟨hp₀,hp₂⟩,(hI₀.inter hI₂o).inter isOpen_Ioo,
    ⟨⟨ha₀,ha₂⟩,by constructor <;> linarith [Real.pi_pos]⟩,?_,K,?_,?_⟩
  · intro v hv
    exact ⟨hv.2.1,by linarith [hv.2.2]⟩
  · intro q hq
    apply AntilipschitzWith.of_le_mul_dist
    intro v w
    exact (hK q hq.1).le_mul_dist ⟨v.1,v.2.1.1⟩ ⟨w.1,w.2.1.1⟩
  · intro q hq v hv
    have hh := hsub (show (q,v) ∈ P₁ ×ˢ I₁ from ⟨hP₂ hq.2,hI₂ hv.1.2⟩)
    exact ⟨hh.1,hh.2.1,Metric.ball_subset_closedBall hh.2.2⟩
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma angleChartMeas_le : angleChartMeasure ≤ volume := Measure.restrict_le_self
lemma angleChart_preserving : MeasurePreserving angleChart angleChartMeasure
    ((volume : Measure Angles).prod volume) := by
  have h := (AddCircle.measurePreserving_mk (2*Real.pi) 0).prod
    (AddCircle.measurePreserving_mk (2*Real.pi) 0)
  convert h using 1
  · rfl
  · simp only [angleChartMeasure,zero_add,Measure.prod_restrict,← Measure.volume_eq_prod]
lemma angleChart_measure : (angleChartMeasure.map angleChart) =
    (ENNReal.ofReal (2*Real.pi))^2 • angularMeasure.prod angularMeasure := by
  rw [angleChart_preserving.map_eq,AddCircle.volume_eq_smul_haarAddCircle,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,pow_two]
  rfl
lemma integral_angular_eq_chart {f : Angles × Angles → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂angularMeasure.prod angularMeasure) =
      ((2*Real.pi)^2)⁻¹ * ∫ q, f (angleChart q) ∂angleChartMeasure := by
  have h := integral_map (μ := angleChartMeasure) angleChart_preserving.measurable.aemeasurable hf.aestronglyMeasurable
  rw [angleChart_measure,integral_smul_measure,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi),smul_eq_mul] at h
  rw [← h]
  field_simp
lemma direction_realPlane (t : ℝ) : Complex.equivRealProdCLM (direction (t : Angles)) =
    (Real.cos t,Real.sin t) := by
  rw [direction_real,Circle.coe_exp,Complex.exp_mul_I]
  ext <;> simp [Complex.cos_ofReal_re,Complex.sin_ofReal_re]
lemma circleSum_chart (x : ℂ) (r : ℝ) (q : RealPlane) :
    Complex.equivRealProdCLM (x+(r : ℂ)*direction (angleChart q).1+direction (angleChart q).2) =
      Complex.equivRealProdCLM x+circleSum r q := by
  change Complex.equivRealProdCLM (x+(r : ℂ)*direction (q.1 : Angles)+direction (q.2 : Angles)) = _
  rw [map_add,map_add]
  have h : (r : ℂ)*direction (q.1 : Angles) = r • direction (q.1 : Angles) := by simp
  rw [h,map_smul,direction_realPlane,direction_realPlane]
  ext <;> simp [circleSum,add_assoc]
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace EuclideanFiveColor
lemma volume_preimage_bound {F : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} {K : ℝ≥0}
    (hF : AntilipschitzWith K (s.domRestrict F)) (A : Set (ℝ × ℝ)) :
    volume (F ⁻¹' A ∩ s) ≤ (K : ENNReal)^2 * volume A := by
  have he : Subtype.val '' ((s.domRestrict F) ⁻¹' A) = F ⁻¹' A ∩ s := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩; exact ⟨hq,q.2⟩
    · rintro ⟨hp,hs⟩; exact ⟨⟨p,hs⟩,hp,rfl⟩
  have hi := (isometry_subtype_coe : Isometry (Subtype.val : s → ℝ × ℝ)).hausdorffMeasure_image
    (Or.inl (by norm_num : (0 : ℝ)≤2)) ((s.domRestrict F) ⁻¹' A)
  have ha := hF.hausdorffMeasure_preimage_le (by norm_num : (0 : ℝ)≤2) A
  rw [he,hausdorffMeasure_prod_real] at hi
  rw [← hi,hausdorffMeasure_prod_real,ENNReal.rpow_two] at ha
  exact ha
lemma map_restrict_volume_le {F : ℝ × ℝ → ℝ × ℝ} (hm : Measurable F)
    {s B : Set (ℝ × ℝ)} (_hB : MeasurableSet B) {K : ℝ≥0}
    (hF : AntilipschitzWith K (s.domRestrict F)) (himage : MapsTo F s B) :
    (volume.restrict s).map F ≤ ((K^2 : ℝ≥0) : ENNReal) • volume.restrict B := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),Measure.smul_apply,
    Measure.restrict_apply hA,smul_eq_mul,ENNReal.coe_pow]
  have he : F ⁻¹' A ∩ s = F ⁻¹' (A ∩ B) ∩ s := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1,himage hx.2⟩,hx.2⟩,fun hx => ⟨hx.1.1,hx.2⟩⟩
  rw [he]
  exact volume_preimage_bound hF (A ∩ B)
lemma antilipschitz_small_perturbation {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {F G : X → E} {K L : ℝ≥0} (hf : AntilipschitzWith K F)
    (hg : LipschitzWith L G) {a : ℝ} (ha : (K : ℝ)*‖a‖*(L : ℝ) ≤ 1/2) :
    AntilipschitzWith (2*K) (fun x => F x+a • G x) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h1 := hf.le_mul_dist x y
  have h2 := hg.dist_le_mul x y
  have h3 : dist (F x) (F y) ≤ dist (F x+a • G x) (F y+a • G y) + ‖a‖*dist (G x) (G y) := by
    simpa only [add_sub_cancel_right,dist_smul₀] using
      dist_sub_sub_le (F x+a • G x) (a • G x) (F y+a • G y) (a • G y)
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right h4 _)) K.2
  have h6 := mul_le_mul_of_nonneg_right ha (dist_nonneg (x := x) (y := y))
  simp only [NNReal.coe_mul,NNReal.coe_ofNat]
  nlinarith
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma realDirection_norm_le (t : ℝ) : ‖(Real.cos t,Real.sin t)‖ ≤ (1 : ℝ) := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one t,
    by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one t⟩
lemma circleSum_decompose (r : ℝ) (q : RealPlane) :
    circleSum r q = r • (Real.cos q.1,Real.sin q.1) + (Real.cos q.2,Real.sin q.2) := rfl
lemma circleSum_norm_le (r : ℝ) (q : RealPlane) : ‖circleSum r q‖ ≤ |r|+1 := by
  rw [circleSum_decompose]
  calc
    _ ≤ ‖r • (Real.cos q.1,Real.sin q.1)‖+‖(Real.cos q.2,Real.sin q.2)‖ := norm_add_le _ _
    _ ≤ |r| * 1+1 := by rw [norm_smul]; exact add_le_add (mul_le_mul_of_nonneg_left (realDirection_norm_le _) (norm_nonneg r)) (realDirection_norm_le _)
    _ = _ := by ring
lemma circleSum_perturb_identity (r : ℝ) (q : RealPlane) :
    circleSum r q = circleSum 1 q + (r-1) • (Real.cos q.1,Real.sin q.1) := by
  apply Prod.ext
  · change r*Real.cos q.1+Real.cos q.2 = 1*Real.cos q.1+Real.cos q.2+(r-1)*Real.cos q.1
    ring
  · change r*Real.sin q.1+Real.sin q.2 = 1*Real.sin q.1+Real.sin q.2+(r-1)*Real.sin q.1
    ring
lemma circleSum_parameter_tendsto {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (q : RealPlane) :
    Tendsto (fun n => circleSum (r n) q) atTop (𝓝 (circleSum 1 q)) := by
  exact (hr.mul_const (Real.cos q.1) |>.add_const (Real.cos q.2)).prodMk_nhds
    (hr.mul_const (Real.sin q.1) |>.add_const (Real.sin q.2))
lemma circleSum_eventual_image {r : ℕ → ℝ} {y : ℕ → RealPlane} {x : RealPlane}
    (hr : Tendsto r atTop (𝓝 1)) (hy : Tendsto y atTop (𝓝 x)) :
    ∀ᶠ n in atTop, ∀ q, y n+circleSum (r n) q ∈ Metric.closedBall x 4 := by
  filter_upwards [hr.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ)<1)),
    hy.eventually (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ)<1))] with n hn hyn
  intro q
  have hh := circleSum_norm_le (r n) q
  have hb : |r n| ≤ 2 := by
    have ht := norm_le_norm_sub_add (r n) (1 : ℝ)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_one] at ht
    rw [Real.dist_eq] at hn
    linarith
  rw [Metric.mem_closedBall]
  calc
    _ ≤ dist (y n+circleSum (r n) q) (y n)+dist (y n) x := dist_triangle _ _ _
    _ = ‖circleSum (r n) q‖+dist (y n) x := by rw [dist_eq_norm,add_sub_cancel_left]
    _ ≤ 4 := by linarith
lemma circleSum_limit_image (x q : RealPlane) : x+circleSum 1 q ∈ Metric.closedBall x 4 := by
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hh := circleSum_norm_le 1 q
  norm_num at hh
  linarith
lemma circleSum_eventual_antilipschitz {V : Set RealPlane} {K : ℝ≥0}
    (hK : AntilipschitzWith K (V.domRestrict (circleSum 1)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (y : ℕ → RealPlane) :
    ∀ᶠ n in atTop, AntilipschitzWith (2*K) (V.domRestrict (fun q => y n+circleSum (r n) q)) := by
  have hD : LipschitzWith 1 (fun q : V => (Real.cos q.1.1,Real.sin q.1.1)) := by
    have hf : LipschitzWith 1 (fun q : V => q.1.1) := LipschitzWith.of_dist_le_mul (fun q p => by
      simp only [NNReal.coe_one,one_mul]
      exact le_max_left _ _)
    simpa only [Function.comp_def,one_mul] using realDirection_lipschitz.comp hf
  have ht : Tendsto (fun n => (K : ℝ)*‖r n-1‖) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => r n-1) atTop (𝓝 0) := by simpa using hr.sub_const 1
    simpa using hh.norm.const_mul (K : ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1/2))] with n hn
  have ha := antilipschitz_small_perturbation hK hD (a := r n-1) (by simpa using le_of_lt hn)
  apply AntilipschitzWith.of_le_mul_dist
  intro q p
  have hh := ha.le_mul_dist q p
  simpa only [Set.domRestrict_apply,dist_add_left,← circleSum_perturb_identity] using hh
lemma circleSum_limit_antilipschitz {V : Set RealPlane} {K : ℝ≥0}
    (hK : AntilipschitzWith K (V.domRestrict (circleSum 1))) (x : RealPlane) :
    AntilipschitzWith (2*K) (V.domRestrict (fun q => x+circleSum 1 q)) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro q p
  have hh := hK.le_mul_dist q p
  simpa only [Set.domRestrict_apply,dist_add_left] using hh.trans
    (mul_le_mul_of_nonneg_right (by simp only [NNReal.coe_mul,NNReal.coe_ofNat]; linarith [K.2] : (K : ℝ)≤ ((2*K : ℝ≥0) : ℝ)) dist_nonneg)
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma measure_null_of_locally_null_on_conull {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] {μ : Measure X} {R A : Set X}
    (hR : μ Rᶜ = 0) (h : ∀ x ∈ R, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ μ (A ∩ V) = 0) :
    μ A = 0 := by
  classical
  choose V hVo hxV hV0 using (fun x : R => h x.1 x.2)
  obtain ⟨t,ht,hcov⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover V hVo
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩)
  have hu : μ (⋃ i ∈ t, A ∩ V i) = 0 := (measure_biUnion_null_iff ht).mpr (fun i _ => hV0 i)
  apply measure_mono_null (t := Rᶜ ∪ ⋃ i ∈ t, A ∩ V i) _ (measure_union_null hR hu)
  intro x hx
  by_cases hr : x ∈ R
  · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcov hr)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hx,hxi⟩)
  · exact Or.inl hr
lemma circleSum_regular_ae : ∀ᵐ p : RealPlane ∂volume, Real.sin (p.2-p.1) ≠ 0 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · exact Eventually.of_forall fun t => by
      have hs : {s : ℝ | Real.sin (s-t)=0} ⊆ Set.range (fun n : ℤ => t+n*Real.pi) := by
        intro s h
        obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp h
        exact ⟨n,by linarith⟩
      change volume {s : ℝ | ¬ Real.sin (s-t) ≠ 0} = 0
      simpa only [not_not] using measure_mono_null hs ((countable_range _).measure_zero volume)
  · exact (measurableSet_eq_fun (Real.measurable_sin.comp (measurable_snd.sub measurable_fst)) measurable_const).compl
lemma circleSum_preimage_null {r : ℝ} (hr : r ≠ 0) {A : Set RealPlane} (hA : volume A=0) :
    volume (circleSum r ⁻¹' A)=0 := by
  apply measure_null_of_locally_null_on_conull (μ := (volume : Measure RealPlane))
    (R := {p : RealPlane | Real.sin (p.2-p.1) ≠ 0}) (A := circleSum r ⁻¹' A) circleSum_regular_ae
  intro p hp
  obtain ⟨s,hso,hps,K,hK⟩ := circleSum_local_antilipschitz (mul_ne_zero hr hp)
  refine ⟨s,hso,hps,?_⟩
  have hh := volume_preimage_bound hK A
  rw [hA,mul_zero] at hh
  exact nonpos_iff_eq_zero.mp hh
lemma circleSum_quasiMeasurePreserving {r : ℝ} (hr : r ≠ 0) :
    Measure.QuasiMeasurePreserving (circleSum r) volume volume := by
  refine ⟨(circleSum_continuous r).measurable,Measure.AbsolutelyContinuous.mk (fun A hA hz => ?_)⟩
  rw [Measure.map_apply (circleSum_continuous r).measurable hA]
  exact circleSum_preimage_null hr hz
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_CircleTransport
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglesNontrivial _root_.OAI.EuclideanFiveColor.angularMeasure_nullSingleton _root_.OAI.EuclideanFiveColor.instFactNeENNRealOfNatTop_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory Set Filter Topology
namespace EuclideanFiveColor
/-- A uniformly bounded nonnegative sequence converging locally in L¹ on a conull open
cover converges globally in L¹ for a finite inner-regular measure. -/
lemma tendsto_integral_of_local_cover {X I : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {F : ℕ → X → ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1)
    (V : I → Set X) (hVo : ∀ i, IsOpen (V i)) (hfull : ∀ᵐ x ∂μ, x ∈ ⋃ i, V i)
    (hlocal : ∀ i, Tendsto (fun n => ∫ x in V i, F n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hKU,hK,hμK⟩ := (isOpen_iUnion hVo).measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (by exact ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hε)))
  have hδ : μ Kᶜ < ENNReal.ofReal (ε/2) := by
    have he : (Kᶜ : Set X) =ᵐ[μ] ((⋃ i, V i) \ K : Set X) := by
      filter_upwards [hfull] with x hx
      exact propext ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩
    exact (measure_congr he).trans_lt hμK
  have hδr : μ.real Kᶜ < ε/2 := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (ENNReal.ofReal_ne_top)).mpr hδ
    simpa only [Measure.real,ENNReal.toReal_ofReal (le_of_lt (half_pos hε))] using hh
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover V hVo hKU
  have hlim : Tendsto (fun n => ∑ i ∈ J, ∫ x in V i, F n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum J (fun i _ => hlocal i)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (half_pos hε)
  refine ⟨N,fun n hn => ?_⟩
  have hmaj : (∫ x, F n x ∂μ) ≤ (∑ i ∈ J, ∫ x in V i, F n x ∂μ) + μ.real Kᶜ := by
    have hJJ : Integrable (fun x => ∑ i ∈ J, (V i).indicator (F n) x) μ :=
      integrable_finsetSum J (fun i _ => (hF n).indicator (hVo i).measurableSet)
    have hCC : Integrable (Kᶜ.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const _).indicator hK.measurableSet.compl
    have hi := integral_mono (hF n) (hJJ.add hCC) (fun x => by
      have hs (i : I) : 0 ≤ (V i).indicator (F n) x := indicator_nonneg (fun y _ => (hb n y).1) x
      by_cases hx : x ∈ K
      · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hJ hx)
        have hsum := Finset.single_le_sum (fun j _ => hs j) hi
        simp only [Pi.add_apply,indicator_of_notMem (show x ∉ Kᶜ from not_not.mpr hx),add_zero]
        exact (by simpa only [indicator_of_mem hxi] using hsum)
      · change F n x ≤ (∑ i ∈ J, (V i).indicator (F n) x) + Kᶜ.indicator (fun _ => (1 : ℝ)) x
        rw [indicator_of_mem hx]
        linarith [Finset.sum_nonneg (fun i (_ : i ∈ J) => hs i), (hb n x).2])
    apply hi.trans_eq
    refine (integral_add hJJ hCC).trans ?_
    apply congrArg₂ (·+·)
    · exact (integral_finsetSum J (fun i _ => (hF n).indicator (hVo i).measurableSet)).trans
        (Finset.sum_congr rfl (fun i _ => integral_indicator (hVo i).measurableSet))
    · rw [integral_indicator hK.measurableSet.compl]
      simp only [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => (hb n x).1)]
  have hh := hN n hn
  have hs0 : 0 ≤ ∑ i ∈ J, ∫ x in V i, F n x ∂μ :=
    Finset.sum_nonneg fun i _ => integral_nonneg (fun x => (hb n x).1)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hs0] at hh
  linarith
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma bounded_difference_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Integrable (fun x => ‖f x-g x‖) μ := by
  apply Integrable.of_bound ((hf.sub hg).norm.aestronglyMeasurable) 1
  exact Eventually.of_forall fun x => by
    rw [norm_norm,Real.norm_eq_abs,abs_le]
    change -1 ≤ f x-g x ∧ f x-g x ≤ 1
    constructor <;> linarith [(hfb x).1,(hfb x).2,(hgb x).1,(hgb x).2]
lemma circleSum_tendsto_L1 {μ : Measure RealPlane} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] (hμ : μ ≤ volume)
    {r : ℕ → ℝ} {y : ℕ → RealPlane} {x : RealPlane}
    (hr : Tendsto r atTop (𝓝 1)) (hy : Tendsto y atTop (𝓝 x))
    {f : RealPlane → ℝ} (hf : Measurable f) (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Tendsto (fun n => ∫ q, ‖f (y n+circleSum (r n) q)-f (x+circleSum 1 q)‖ ∂μ) atTop (𝓝 0) := by
  classical
  let T : ℕ → RealPlane → RealPlane := fun n q => y n+circleSum (r n) q
  let S : RealPlane → RealPlane := fun q => x+circleSum 1 q
  have hT (n : ℕ) : Measurable (T n) := (continuous_const.add (circleSum_continuous _)).measurable
  have hS : Measurable S := (continuous_const.add (circleSum_continuous _)).measurable
  let R : Set RealPlane := {p | Real.sin (p.2-p.1) ≠ 0}
  have hex : ∀ p : R, ∃ V : Set RealPlane, IsOpen V ∧ p.1 ∈ V ∧
      ∃ K : ℝ≥0, AntilipschitzWith K (V.domRestrict (circleSum 1)) := by
    intro p
    exact circleSum_local_antilipschitz (by simpa only [one_mul] using (show Real.sin (p.1.2-p.1.1) ≠ 0 from p.2))
  choose V hVo hpV K hK using hex
  have hfull : ∀ᵐ q ∂μ, q ∈ ⋃ p : R, V p := by
    filter_upwards [circleSum_regular_ae.filter_mono (ae_mono hμ)] with q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hpV ⟨q,hq⟩⟩
  apply tendsto_integral_of_local_cover (μ := μ)
    (fun n => bounded_difference_integrable (hf.comp (hT n)) (hf.comp hS)
      (fun q => hfb (T n q)) (fun q => hfb (S q)))
    (fun n q => ⟨norm_nonneg _,by
      rw [Real.norm_eq_abs,abs_le]
      change -1 ≤ f (T n q)-f (S q) ∧ f (T n q)-f (S q) ≤ 1
      constructor <;> linarith [(hfb (T n q)).1,(hfb (T n q)).2,(hfb (S q)).1,(hfb (S q)).2]⟩)
    V hVo hfull
  intro p
  let B := Metric.closedBall x (4 : ℝ)
  let ν : Measure RealPlane := volume.restrict B
  have hB : MeasurableSet B := measurableSet_closedBall
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using (isCompact_closedBall x 4).measure_lt_top⟩
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hfb z).1]; exact (hfb z).2)
  have hmapT : ∀ᶠ n in atTop, ((μ.restrict (V p)).map (T n)) ≤
      (((2*K p)^2 : ℝ≥0) : ENNReal) • ν := by
    filter_upwards [circleSum_eventual_image hr hy,circleSum_eventual_antilipschitz (hK p) hr y] with n hn ha
    apply (Measure.map_mono (Measure.restrict_mono_measure hμ (V p)) (hT n)).trans
    exact map_restrict_volume_le (hT n) hB ha (fun q _ => hn q)
  have hmapS : ((μ.restrict (V p)).map S) ≤ (((2*K p)^2 : ℝ≥0) : ENNReal) • ν := by
    apply (Measure.map_mono (Measure.restrict_mono_measure hμ (V p)) hS).trans
    exact map_restrict_volume_le hS hB (circleSum_limit_antilipschitz (hK p) x)
      (fun q _ => circleSum_limit_image x q)
  apply tendsto_integral_norm_comp_sub_eventual hT hS hmapT hmapS _ hfi
  exact Eventually.of_forall fun q => hy.add (circleSum_parameter_tendsto hr q)
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma angularSum_measurable (x : ℂ) (r : ℝ) : Measurable (angularSum x r) :=
  (measurable_const.add (measurable_const.mul (direction_continuous.measurable.comp measurable_fst))).add
    (direction_continuous.measurable.comp measurable_snd)
lemma angularSum_chart (x : ℂ) (r : ℝ) (q : RealPlane) :
    angularSum x r (angleChart q) = Complex.equivRealProdCLM.symm
      (Complex.equivRealProdCLM x+circleSum r q) := by
  apply Complex.equivRealProdCLM.injective
  simpa only [angularSum,ContinuousLinearEquiv.apply_symm_apply] using circleSum_chart x r q
lemma angularSum_quasiMeasurePreserving (x : ℂ) {r : ℝ} (hr : r ≠ 0) :
    Measure.QuasiMeasurePreserving (angularSum x r) (angularMeasure.prod angularMeasure) volume := by
  have hreal : Measure.QuasiMeasurePreserving
      (fun q => Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM x+circleSum r q)) volume volume :=
    (Complex.volume_preserving_equiv_real_prod.symm).quasiMeasurePreserving.comp
      ((measurePreserving_add_left volume (Complex.equivRealProdCLM x)).quasiMeasurePreserving.comp
        (circleSum_quasiMeasurePreserving hr))
  refine ⟨angularSum_measurable x r,Measure.AbsolutelyContinuous.mk (fun A hA hz => ?_)⟩
  rw [Measure.map_apply (angularSum_measurable x r) hA]
  have hpre : angleChartMeasure (angleChart ⁻¹' (angularSum x r ⁻¹' A))=0 := by
    apply le_antisymm _ bot_le
    apply (angleChartMeas_le _).trans
    have hz' := hreal.preimage_null hz
    simpa [preimage_preimage,Function.comp_def,angularSum_chart] using le_of_eq hz'
  have hz' : (ENNReal.ofReal (2*Real.pi))^2 *
      (angularMeasure.prod angularMeasure) (angularSum x r ⁻¹' A)=0 := by
    rw [← smul_eq_mul,← Measure.smul_apply,← angleChart_measure,
      Measure.map_apply angleChart_preserving.measurable ((angularSum_measurable x r) hA)]
    exact hpre
  exact (mul_eq_zero.mp hz').resolve_left (by positivity)
lemma angularSum_tendsto_L1 {r : ℕ → ℝ} {y : ℕ → ℂ} {x : ℂ}
    (hr : Tendsto r atTop (𝓝 1)) (hy : Tendsto y atTop (𝓝 x))
    {f : ℂ → ℝ} (hf : Measurable f) (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Tendsto (fun n => ∫ p, ‖f (angularSum (y n) (r n) p)-f (angularSum x 1 p)‖
      ∂angularMeasure.prod angularMeasure) atTop (𝓝 0) := by
  have h := circleSum_tendsto_L1 (μ := angleChartMeasure) angleChartMeas_le hr
    (Complex.equivRealProdCLM.continuous.tendsto x |>.comp hy)
    (hf.comp Complex.equivRealProdCLM.symm.continuous.measurable)
    (fun z => hfb (Complex.equivRealProdCLM.symm z))
  have he := h.const_mul (((2*Real.pi)^2)⁻¹)
  simp only [mul_zero] at he
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  ext n
  simpa only [Function.comp_def,Pi.sub_apply,angularSum_chart] using
    (integral_angular_eq_chart (f := fun p => ‖f (angularSum (y n) (r n) p)-f (angularSum x 1 p)‖)
      (((hf.comp (angularSum_measurable _ _)).sub (hf.comp (angularSum_measurable _ _))).norm))
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set MeasureTheory
namespace EuclideanFiveColor
lemma samplingParameter_tendsto {x z : ℂ} {y : ℕ → ℂ} {r : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 z)) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => samplingParameter x (y n) (r n)) atTop (𝓝 (samplingParameter x z 1)) :=
  (Complex.equivRealProdCLM.continuous.continuousAt.tendsto.comp (hy.sub_const x)).prodMk_nhds hr
lemma circleTarget_sampling (x y : ℂ) (r f : ℝ) :
    Complex.equivRealProdCLM x + circleTarget (samplingParameter x y r,f) =
      Complex.equivRealProdCLM (y+(r : ℂ)*direction (f : Angles)) := by
  have he : (r : ℂ)*direction (f : Angles)=r • direction (f : Angles) := by simp
  rw [he,map_add,map_smul,direction_realPlane]
  simp only [circleTarget,samplingParameter,map_sub]
  abel
lemma circleInverse_sampling {t u : ℝ} (h : Real.sin (u-t) ≠ 0) {x y : ℂ} {r f : ℝ}
    (ht : circleTarget (samplingParameter x y r,f) ∈ (circleInverseHomeo h).target) :
    y+(r : ℂ)*direction (f : Angles) =
      angularSum x 1 (angleChart (circleInverse h (circleTarget (samplingParameter x y r,f)))) := by
  rw [angularSum_chart,circleInverse_right h ht]
  apply Complex.equivRealProdCLM.injective
  exact (circleTarget_sampling x y r f).symm
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology
namespace EuclideanFiveColor
lemma binaryTarget_eq (d t : ℝ) : binaryTarget d t=binaryPhi d t+binaryBeta d t := by
  simp only [binaryTarget,binaryCircleMap,binaryPhi,binaryBeta,binaryQ,Real.sin_neg,Real.cos_neg,
    mul_neg,neg_div,Real.arctan_neg]
  ring
lemma binaryOther_eq (d t : ℝ) : binaryOther d t=binaryPhi d t+Real.pi-binaryBeta d t := by
  dsimp [binaryOther,binaryCircleMap,binaryPhi,binaryBeta]
  ring
lemma binaryPhi_trig {d : ℝ} (hd : |d|<1/2) (t : ℝ) :
    Real.cos (binaryPhi d t)=(Real.cos t-d)/Real.sqrt (binaryQ d t) ∧
    Real.sin (binaryPhi d t)=Real.sin t/Real.sqrt (binaryQ d t) := by
  have hq := binaryQ_range hd t
  have hsq : Real.sqrt (binaryQ d t) ≠ 0 := Real.sqrt_ne_zero'.mpr hq.1
  have hi := binary_arctan_identity d t
  have he : 1+(d*Real.sin t/(1-d*Real.cos t))^2=binaryQ d t/(1-d*Real.cos t)^2 := by
    field_simp [hq.2.2.ne']
    nlinarith [hi]
  have hs : Real.sqrt (1+(d*Real.sin t/(1-d*Real.cos t))^2)=Real.sqrt (binaryQ d t)/(1-d*Real.cos t) := by
    rw [he,Real.sqrt_div hq.1.le,Real.sqrt_sq hq.2.2.le]
  have hcθ : Real.cos (Real.arctan (d*Real.sin t/(1-d*Real.cos t)))=(1-d*Real.cos t)/Real.sqrt (binaryQ d t) := by
    rw [Real.cos_arctan,hs]
    field_simp
  have hsθ : Real.sin (Real.arctan (d*Real.sin t/(1-d*Real.cos t)))=d*Real.sin t/Real.sqrt (binaryQ d t) := by
    rw [Real.sin_arctan,hs]
    field_simp [hq.2.2.ne']
  dsimp [binaryPhi]
  simp only [Real.cos_add,Real.sin_add,hcθ,hsθ]
  constructor
  · field_simp [hq.2.2.ne',hsq]
    linear_combination -d*(Real.sin_sq_add_cos_sq t)
  · field_simp [hq.2.2.ne',hsq]
    ring
lemma binaryBeta_trig {d : ℝ} (hd : |d|<1/2) (t : ℝ) :
    Real.cos (binaryBeta d t)=Real.sqrt (binaryQ d t)/2 ∧
    Real.sin (binaryBeta d t)=Real.sqrt (1-binaryQ d t/4) := by
  have hq := binaryQ_range hd t
  have hs := Real.sq_sqrt hq.1.le
  have hs' : Real.sqrt (binaryQ d t)/2 ≤ 1 := by nlinarith [Real.sqrt_nonneg (binaryQ d t)]
  constructor
  · exact Real.cos_arccos (by linarith [Real.sqrt_nonneg (binaryQ d t)]) hs'
  · dsimp [binaryBeta]
    rw [Real.sin_arccos]
    congr 1
    nlinarith
lemma binary_geometry {d : ℝ} (hd : |d|<1/2) (t : ℝ) :
    d+Real.cos (binaryTarget d t)=Real.cos t+Real.cos (binaryOther d t) ∧
    Real.sin (binaryTarget d t)=Real.sin t+Real.sin (binaryOther d t) := by
  have hp := binaryPhi_trig hd t
  have hb := binaryBeta_trig hd t
  have hq := binaryQ_range hd t
  have hs : Real.sqrt (binaryQ d t) ≠ 0 := Real.sqrt_ne_zero'.mpr hq.1
  rw [binaryTarget_eq,binaryOther_eq,
    show binaryPhi d t+Real.pi-binaryBeta d t=(binaryPhi d t-binaryBeta d t)+Real.pi by ring,
    Real.cos_add_pi,Real.sin_add_pi,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub,hp.1,hp.2,hb.1,hb.2]
  constructor <;> field_simp <;> ring
lemma binaryTarget_hasDeriv {d : ℝ} (hd : |d|<1/2) (t : ℝ) :
    HasDerivAt (binaryTarget d) (1+d*binaryB d (-t)) t := by
  convert ((binaryCircleMap_hasDeriv_t hd (-t)).comp t (hasDerivAt_neg t)).neg.add_const (Real.pi/3) using 1 <;>
    first | rfl | ring
lemma binaryOther_hasDeriv {d : ℝ} (hd : |d|<1/2) (t : ℝ) :
    HasDerivAt (binaryOther d) (1+d*binaryB d t) t := by
  exact (binaryCircleMap_hasDeriv_t hd t).add_const (2*(Real.pi/3))
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology
namespace EuclideanFiveColor
lemma binary_nonparallel {d : ℝ} (hd : |d|<1/2) (t : ℝ) :
    Real.sin (binaryOther d t-t) ≠ 0 := by
  intro hz
  have hq := binaryQ_range (show |-d|<1/2 by simpa only [abs_neg] using hd) (binaryTarget d t)
  have hg := binary_geometry hd t
  have hs := Real.sin_sq_add_cos_sq (binaryOther d t-t)
  rw [hz] at hs
  have hi : binaryQ (-d) (binaryTarget d t)=2+2*Real.cos (binaryOther d t-t) := by
    have hc := Real.sin_sq_add_cos_sq t
    have hh := Real.sin_sq_add_cos_sq (binaryOther d t)
    have ht := Real.sin_sq_add_cos_sq (binaryTarget d t)
    dsimp only [binaryQ]
    rw [Real.cos_sub]
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inl hg.1),sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inl hg.2)]
  rw [hi] at hq
  nlinarith [sq_nonneg (Real.cos (binaryOther d t-t))]
lemma binary_geometry_rotated {x z : ℂ} {d φ : ℝ} (hd : |d|<1/2)
    (hxr : (z-x).re=d*Real.cos φ) (hxi : (z-x).im=d*Real.sin φ) (t : ℝ) :
    circleTarget (samplingParameter x z 1,binaryTarget d t+φ)=
      circleSum 1 (t+φ,binaryOther d t+φ) := by
  have hg := binary_geometry hd t
  simp only [circleTarget,samplingParameter,one_smul,circleSum,one_mul]
  apply Prod.ext
  · change (z-x).re+Real.cos (binaryTarget d t+φ)=Real.cos (t+φ)+Real.cos (binaryOther d t+φ)
    rw [hxr,Real.cos_add,Real.cos_add,Real.cos_add]
    linear_combination Real.cos φ*hg.1-Real.sin φ*hg.2
  · change (z-x).im+Real.sin (binaryTarget d t+φ)=Real.sin (t+φ)+Real.sin (binaryOther d t+φ)
    rw [hxi,Real.sin_add,Real.sin_add,Real.sin_add]
    linear_combination Real.sin φ*hg.1+Real.cos φ*hg.2
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_WeakColoring
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglesNontrivial _root_.OAI.EuclideanFiveColor.angularMeasure_nullSingleton _root_.OAI.EuclideanFiveColor.instFactNeENNRealOfNatTop_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace EuclideanFiveColor
lemma shiftL2_ae (z : ℂ) (f : PlaneL2) : shiftL2 z f =ᵐ[volume] fun x => f (x+z) :=
  Lp.coeFn_compMeasurePreserving f _
lemma shiftL2_continuous (f : PlaneL2) : Continuous (fun z => shiftL2 z f) := by
  let g : C(ℂ,C(ℂ,ℂ)) := (ContinuousMap.mk (fun p : ℂ × ℂ => p.2+p.1) (by fun_prop)).curry
  exact continuous_const.compMeasurePreservingLp g.continuous (fun z => measurePreserving_add_right volume z) (by simp)
lemma product_zero_of_inner_zero (f g : PlaneL2) (hf : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hg : ∀ᵐ x ∂volume, 0 ≤ g x) (h : ⟪f,g⟫ = 0) :
    ∀ᵐ x ∂volume, f x*g x=0 := by
  have hi : Integrable (fun x : ℂ => f x*g x) volume := by
    simpa [RCLike.inner_apply,mul_comm] using (L2.integrable_inner (𝕜 := ℝ) f g)
  have hn : ∀ᵐ x ∂volume, 0 ≤ f x*g x := by
    filter_upwards [hf,hg] with x hx hy
    exact mul_nonneg hx hy
  rw [L2.inner_def] at h
  apply (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
  simpa [RCLike.inner_apply,mul_comm] using h
/-- AE exclusions over any full-support parameter measure upgrade to every parameter. -/
lemma all_parameters_product_zero {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    (μ : Measure T) [μ.IsOpenPosMeasure] (d : T → ℂ) (hd : Continuous d)
    (f : PlaneL2) (hf : ∀ᵐ x ∂volume, 0 ≤ f x)
    (ho : ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure ℂ), f x*f (x+d t)=0) :
    ∀ t : T, ∀ᵐ x ∂(volume : Measure ℂ), f x*f (x+d t)=0 := by
  have hc : Continuous (fun t : T => ⟪f,shiftL2 (d t) f⟫) :=
    continuous_const.inner ((shiftL2_continuous f).comp hd)
  have hz : (fun t : T => ⟪f,shiftL2 (d t) f⟫) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [ho] with t ht
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [shiftL2_ae (d t) f,ht] with x hx hh
    simpa [RCLike.inner_apply,mul_comm,hx] using hh
  have he := (hc.ae_eq_iff_eq μ continuous_const).mp hz
  intro t
  have hg : ∀ᵐ x ∂volume, 0 ≤ shiftL2 (d t) f x := by
    filter_upwards [shiftL2_ae (d t) f,
      (measurePreserving_add_right volume (d t)).quasiMeasurePreserving.ae hf] with x hx hh
    simpa only [hx] using hh
  have h0 := product_zero_of_inner_zero f (shiftL2 (d t) f) hf hg (congrFun he t)
  filter_upwards [h0,shiftL2_ae (d t) f] with x hx hh
  simpa only [hh] using hx
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
include hc
lemma truncatedVector_ae (i : Fin k) (n : ℕ) :
    truncatedVector c hc i n =ᵐ[volume] (truncatedClass c i n).indicator (fun _ => (1 : ℝ)) :=
  MemLp.coeFn_toLp _
lemma weak_all_directions (hweak : WeakColoring k c) :
    ∀ t : Angles, ∀ᵐ z ∂(volume : Measure ℂ), c z ≠ c (z+direction t) := by
  have ho : ∀ᵐ t ∂angularMeasure, ∀ᵐ z ∂(volume : Measure ℂ), c z ≠ c (z+direction t) := by
    apply (Measure.ae_ae_comm ?_).mp (Measure.ae_ae_of_ae_prod hweak.2)
    exact (measurableSet_eq_fun (hc.comp measurable_fst)
      (hc.comp (measurable_fst.add (direction_continuous.measurable.comp measurable_snd)))).compl
  have hz (i : Fin k) (n : ℕ) : ∀ t : Angles, ∀ᵐ z ∂(volume : Measure ℂ),
      truncatedVector c hc i n z*truncatedVector c hc i n (z+direction t)=0 := by
    apply all_parameters_product_zero angularMeasure direction direction_continuous
    · filter_upwards [truncatedVector_ae c hc i n] with z hz
      rw [hz]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · filter_upwards [ho] with t ht
      filter_upwards [ht,truncatedVector_ae c hc i n,
        (measurePreserving_add_right volume (direction t)).quasiMeasurePreserving.ae (truncatedVector_ae c hc i n)] with z hne h1 h2
      rw [h1,h2]
      by_cases h : z ∈ truncatedClass c i n
      · have hh : z+direction t ∉ truncatedClass c i n := fun hh => hne (h.1.trans hh.1.symm)
        simp [Set.indicator_of_notMem hh]
      · simp [Set.indicator_of_notMem h]
  intro t
  have hi : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i : Fin k, ∀ n : ℕ,
      ((truncatedClass c i n).indicator (fun _ => (1 : ℝ)) z)*
      ((truncatedClass c i n).indicator (fun _ => (1 : ℝ)) (z+direction t))=0 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro n
    filter_upwards [hz i n t,truncatedVector_ae c hc i n,
      (measurePreserving_add_right volume (direction t)).quasiMeasurePreserving.ae (truncatedVector_ae c hc i n)] with z h0 h1 h2
    simpa only [h1,h2] using h0
  filter_upwards [hi] with z hz
  intro he
  obtain ⟨n,hn⟩ := exists_nat_gt (max ‖z‖ ‖z+direction t‖)
  have h1 : z ∈ truncatedClass c (c z) n := ⟨rfl,by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (lt_of_le_of_lt (le_max_left _ _) hn).le⟩
  have h2 : z+direction t ∈ truncatedClass c (c z) n := ⟨he.symm,by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (lt_of_le_of_lt (le_max_right _ _) hn).le⟩
  have h0 := hz (c z) n
  simp [Set.indicator_of_mem h1,Set.indicator_of_mem h2] at h0
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma densityOne_disjoint {A B : Set ℂ} (hB : MeasurableSet B)
    (hd : AEDisjoint volume A B) {x : ℂ} (hA : DensityOne A x) : ¬ DensityOne B x := by
  intro hb
  have hh := hA.add hb
  have hle : (1 : ENNReal)+1 ≤ 1 := le_of_tendsto hh (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← ENNReal.add_div,← measure_union₀ (hB.inter measurableSet_closedBall).nullMeasurableSet
      (hd.mono inter_subset_left inter_subset_left)]
    apply (ENNReal.div_le_iff (Metric.measure_closedBall_pos volume x hr).ne'
      ((isCompact_closedBall x r).measure_ne_top)).mpr
    simpa only [one_mul] using measure_mono (union_subset inter_subset_right inter_subset_right))
  norm_num at hle
lemma densityOne_translate {A : Set ℂ} {x u : ℂ} :
    DensityOne ((fun z : ℂ => z+u) ⁻¹' A) x ↔ DensityOne A (x+u) := by
  have he (r : ℝ) : (fun z : ℂ => z+u) ⁻¹' (Metric.closedBall (x+u) r) = Metric.closedBall x r := by
    ext z
    simp only [Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm,add_sub_add_right_eq_sub]
  have h1 (r : ℝ) : volume (((fun z : ℂ => z+u) ⁻¹' A) ∩ Metric.closedBall x r) =
      volume (A ∩ Metric.closedBall (x+u) r) := by
    rw [← he,← Set.preimage_inter,measure_preimage_add_right]
  have h2 (r : ℝ) : volume (Metric.closedBall x r) = volume (Metric.closedBall (x+u) r) := by
    rw [← he,measure_preimage_add_right]
  simp only [DensityOne,h1,h2]
lemma direction_exists {u : ℂ} (hu : ‖u‖=1) : ∃ t, direction t=u := by
  let v : Circle := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  obtain ⟨t,ht⟩ := Circle.exp_surjective v
  exact ⟨(t : Angles),by simpa only [direction_real] using congrArg Subtype.val ht⟩
lemma weak_density_proper {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) (hw : WeakColoring k c)
    (i : Fin k) {x y : ℂ} (hxy : ‖x-y‖=1) (hx : DensityOne {z | c z=i} x) :
    ¬ DensityOne {z | c z=i} y := by
  let u := y-x
  obtain ⟨t,ht⟩ := direction_exists (u := u) (by simpa only [u,norm_sub_rev] using hxy)
  have hd : AEDisjoint volume {z | c z=i} ((fun z : ℂ => z+u) ⁻¹' {z | c z=i}) := by
    apply (measure_eq_zero_iff_ae_notMem).mpr
    filter_upwards [weak_all_directions c hc hw t] with z hz
    rintro ⟨h1,h2⟩
    exact hz (by simpa only [ht] using h1.trans h2.symm)
  have hh := densityOne_disjoint ((measurableSet_eq_fun hc measurable_const).preimage
    (measurable_id.add_const u)) hd hx
  simp only [id_eq] at hh
  rw [densityOne_translate] at hh
  simpa only [u,add_sub_cancel] using hh
lemma ae_density_actual {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) :
    ∀ᵐ x ∂(volume : Measure ℂ), DensityOne {z | c z=c x} x := by
  have hh : ∀ᵐ x ∂(volume : Measure ℂ), ∀ i : Fin k,
      Tendsto (fun r : ℝ => volume ({z | c z=i} ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 (({z | c z=i} : Set ℂ).indicator (1 : ℂ → ENNReal) x)) :=
    ae_all_iff.mpr fun i => Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume
      (measurableSet_eq_fun hc measurable_const)
  filter_upwards [hh] with x hx
  simpa only [DensityOne,Set.indicator_of_mem (show x ∈ {z | c z=c x} from rfl),Pi.one_apply] using hx (c x)
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_Compactness
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglesNontrivial _root_.OAI.EuclideanFiveColor.angularMeasure_nullSingleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace EuclideanFiveColor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
lemma oneL2_ae : oneL2 μ =ᵐ[μ] (fun _ => (1 : ℝ)) := by
  simpa only [oneL2,Set.indicator_univ] using (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top μ Set.univ) (c := (1 : ℝ)))
lemma weak_limit_nonneg {f : ℕ → RealL2 μ} {b : RealL2 μ}
    (ht : ∀ v, Tendsto (fun n => ⟪f n,v⟫) atTop (𝓝 ⟪b,v⟫))
    (hf : ∀ n, 0 ≤ᵐ[μ] f n) : 0 ≤ᵐ[μ] b := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (MemLp.integrable (by norm_num) (Lp.memLp b))
  intro s hs hμs
  have h := ht (indicatorConstLp 2 hs hμs.ne 1)
  have he (v : RealL2 μ) : ⟪v,indicatorConstLp 2 hs hμs.ne 1⟫ = ∫ x in s, v x ∂μ := by
    rw [real_inner_comm,L2.inner_indicatorConstLp_one]
  simp_rw [he] at h
  exact ge_of_tendsto h (Eventually.of_forall fun n => integral_nonneg_of_ae (ae_restrict_of_ae (hf n)))
lemma weak_limit_le_one {f : ℕ → RealL2 μ} {b : RealL2 μ}
    (ht : ∀ v, Tendsto (fun n => ⟪f n,v⟫) atTop (𝓝 ⟪b,v⟫))
    (hf : ∀ n, f n ≤ᵐ[μ] (fun _ => (1 : ℝ))) : b ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
  have hh : 0 ≤ᵐ[μ] (oneL2 μ-b) := weak_limit_nonneg μ
    (f := fun n => oneL2 μ-f n) (fun v => by simpa only [inner_sub_left] using tendsto_const_nhds.sub (ht v)) (fun n => by
      filter_upwards [Lp.coeFn_sub (oneL2 μ) (f n),oneL2_ae μ,hf n] with x hx h1 hn
      simpa only [hx,Pi.sub_apply,Pi.zero_apply,h1,sub_nonneg] using hn)
  filter_upwards [hh,Lp.coeFn_sub (oneL2 μ) b,oneL2_ae μ] with x hx he h1
  simpa only [he,Pi.sub_apply,Pi.zero_apply,h1,sub_nonneg] using hx
lemma weak_limit_sum {ι : Type*} [Fintype ι] {f : ℕ → ι → RealL2 μ} {b : ι → RealL2 μ}
    (ht : ∀ i v, Tendsto (fun n => ⟪f n i,v⟫) atTop (𝓝 ⟪b i,v⟫))
    (hf : ∀ n, ∑ i, f n i = oneL2 μ) : ∑ i, b i = oneL2 μ := by
  apply ext_inner_right ℝ
  intro v
  have hh := tendsto_finsetSum Finset.univ (fun i _ => ht i v)
  simp_rw [← sum_inner,hf] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped RealInnerProductSpace
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k)
lemma sample_sum (hc : Measurable c) (y : ℂ) (r : ℝ) :
    ∑ i, sample c hc y r i = oneL2 angularMeasure := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => sample c hc y r i),
    ae_all_iff.mpr (sample_ae c hc y r),oneL2_ae angularMeasure] with t ht ha h1
  rw [ht,h1]
  simp only [ha,sampleFn]
  simp
end EuclideanFiveColor
end

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace EuclideanFiveColor.WeakBall
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
omit [TopologicalSpace.SeparableSpace E] in
lemma value_eval (a : Space E) (v : E) : ⟪value E a,v⟫ = a.1 v := by
  simp only [value,InnerProductSpace.toDual_symm_apply,WeakDual.toStrongDual_apply]
omit [TopologicalSpace.SeparableSpace E] in
lemma tendsto_iff {I : Type*} {l : Filter I} {f : I → Space E} {b : Space E} :
    Tendsto f l (𝓝 b) ↔ ∀ v : E, Tendsto (fun n => ⟪value E (f n),v⟫) l (𝓝 ⟪value E b,v⟫) := by
  simp only [value_eval]
  rw [tendsto_subtype_rng, tendsto_iff_forall_eval_tendsto_topDualPairing]
  rfl
end EuclideanFiveColor.WeakBall
end

noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace EuclideanFiveColor
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
lemma bounded_test_error {f v g : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hv : Integrable v μ) (hg : Integrable g μ) :
    dist (∫ x, f x*v x ∂μ) (∫ x, f x*g x ∂μ) ≤ ∫ x, ‖v x-g x‖ ∂μ := by
  have hft : MemLp f ⊤ μ := MemLp.of_bound hf 1 hfb
  have hiv : Integrable (fun x => f x*v x) μ := hv.mul_of_top_right hft
  have hig : Integrable (fun x => f x*g x) μ := hg.mul_of_top_right hft
  rw [dist_eq_norm,← integral_sub hiv hig]
  calc
    _ ≤ ∫ x, ‖f x*v x-f x*g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖v x-g x‖ ∂μ := by
      apply integral_mono_ae ((hv.mul_of_top_right hft).sub (hg.mul_of_top_right hft)).norm (hv.sub hg).norm
      filter_upwards [hfb] with x hx
      change ‖f x * v x - f x * g x‖ ≤ ‖v x - g x‖
      rw [← mul_sub,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
lemma weak_L2_to_weakStar {f : ℕ → Lp ℝ 2 μ} {b : Lp ℝ 2 μ}
    (hf : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ 1) (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ 1)
    (ht : ∀ v : Lp ℝ 2 μ, Tendsto (fun n => ⟪f n,v⟫) atTop (𝓝 ⟪b,v⟫))
    {v : X → ℝ} (hv : Integrable v μ) :
    Tendsto (fun n => ∫ x, f n x*v x ∂μ) atTop (𝓝 (∫ x, b x*v x ∂μ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨g,hg,hgm⟩ := (memLp_one_iff_integrable.mpr hv).exists_simpleFunc_eLpNorm_sub_lt (by simp : (1 : ENNReal) ≠ ⊤)
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < ε/3))
  obtain ⟨C,hC⟩ := g.exists_forall_norm_le
  have hg2 : MemLp g 2 μ := MemLp.of_bound g.measurable.aestronglyMeasurable C (Eventually.of_forall hC)
  have hgi : Integrable (fun x => g x) μ := memLp_one_iff_integrable.mp hgm
  have herr : (∫ x, ‖v x-g x‖ ∂μ) < ε/3 := by
    change (∫ x, ‖(v - (fun x => g x)) x‖ ∂μ) < ε/3
    rw [integral_norm_eq_lintegral_enorm (hv.sub hgi).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm]
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hg) ENNReal.ofReal_ne_top).mpr hg |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have he (w : Lp ℝ 2 μ) : ⟪w,hg2.toLp g⟫ = ∫ x, w x*g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    simp [hx, mul_comm]
  have htt := ht (hg2.toLp g)
  simp_rw [he] at htt
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp htt (ε/3) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have h1 := bounded_test_error (Lp.aestronglyMeasurable (f n)) (hf n) hv hgi
  have h2 := bounded_test_error (Lp.aestronglyMeasurable b) hb hv hgi
  calc
    _ ≤ dist (∫ x, f n x*v x ∂μ) (∫ x, f n x*g x ∂μ) +
        dist (∫ x, f n x*g x ∂μ) (∫ x, b x*g x ∂μ) +
        dist (∫ x, b x*g x ∂μ) (∫ x, b x*v x ∂μ) := by
      exact dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (∫ x, b x*g x ∂μ)]; linarith [hN n hn]
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma trace_realization {x : ℂ} {b : TraceVector k} (hb : IsTrace c hc x b) :
    ∃ y : ℕ → ℂ, ∃ r : ℕ → ℝ, (∀ n, TypicalSampling c (y n) (r n)) ∧
      Tendsto y atTop (𝓝 x) ∧ Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun n => sampleCode c hc (y n) (r n)) atTop (𝓝 b) := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp hb
  simp only [nhds_prod_eq] at ht
  refine ⟨fun n => (p n).1,fun n => (p n).2.1,fun n => (hp n).1,ht.fst,ht.snd.fst,?_⟩
  simpa only [show (fun n => (p n).2.2) = (fun n => sampleCode c hc (p n).1 (p n).2.1) from
    funext fun n => (hp n).2] using ht.snd.snd
lemma traceCode_tendsto_iff {I : Type*} {l : Filter I} {f : I → TraceVector k} {b : TraceVector k} :
    Tendsto f l (𝓝 b) ↔ ∀ i v, Tendsto (fun n => ⟪traceValue (f n) i,v⟫) l (𝓝 ⟪traceValue b i,v⟫) := by
  rw [tendsto_pi_nhds]
  exact forall_congr' fun i => WeakBall.tendsto_iff _
lemma trace_bounds {x : ℂ} {b : TraceVector k} (hb : IsTrace c hc x b) :
    (∀ i, 0 ≤ᵐ[angularMeasure] traceValue b i) ∧
    (∀ i, traceValue b i ≤ᵐ[angularMeasure] (fun _ => (1 : ℝ))) ∧
    ∑ i, traceValue b i = oneL2 angularMeasure := by
  obtain ⟨y,r,_,_,_,ht⟩ := trace_realization c hc hb
  have hw := traceCode_tendsto_iff.mp ht
  simp only [traceValue_sampleCode] at hw
  refine ⟨?_,?_,?_⟩
  · intro i
    apply weak_limit_nonneg angularMeasure (hw i)
    intro n
    filter_upwards [sample_ae c hc (y n) (r n) i] with t he
    simpa only [he,Pi.zero_apply] using sampleFn_nonneg c (y n) (r n) i t
  · intro i
    apply weak_limit_le_one angularMeasure (hw i)
    intro n
    filter_upwards [sample_ae c hc (y n) (r n) i] with t he
    simpa only [he] using sampleFn_le_one c (y n) (r n) i t
  · exact weak_limit_sum angularMeasure hw (fun n => sample_sum c hc (y n) (r n))
lemma trace_realization_weakStar {x : ℂ} {b : TraceVector k} (hb : IsTrace c hc x b) :
    ∃ y : ℕ → ℂ, ∃ r : ℕ → ℝ, (∀ n, TypicalSampling c (y n) (r n)) ∧
      Tendsto y atTop (𝓝 x) ∧ Tendsto r atTop (𝓝 1) ∧
      ∀ i (v : Angles → ℝ), Integrable v angularMeasure →
        Tendsto (fun n => ∫ t, sampleFn c (y n) (r n) i t*v t ∂angularMeasure) atTop
          (𝓝 (∫ t, traceValue b i t*v t ∂angularMeasure)) := by
  obtain ⟨y,r,hy,hyt,hrt,hbt⟩ := trace_realization c hc hb
  refine ⟨y,r,hy,hyt,hrt,fun i v hv => ?_⟩
  have hbounds := trace_bounds c hc hb
  have hbn : ∀ᵐ t ∂angularMeasure, ‖traceValue b i t‖ ≤ 1 := by
    filter_upwards [hbounds.1 i,hbounds.2.1 i] with t ht1 ht2
    rwa [Real.norm_eq_abs,abs_of_nonneg ht1]
  have hsn (n : ℕ) : ∀ᵐ t ∂angularMeasure, ‖sample c hc (y n) (r n) i t‖ ≤ 1 := by
    filter_upwards [sample_ae c hc (y n) (r n) i] with t ht
    rw [ht,Real.norm_eq_abs,abs_of_nonneg (sampleFn_nonneg c _ _ _ t)]
    exact sampleFn_le_one c _ _ _ t
  have hw := weak_L2_to_weakStar hsn hbn
    (by simpa only [traceValue_sampleCode] using (traceCode_tendsto_iff.mp hbt) i) hv
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  ext n
  exact (integral_congr_ae ((sample_ae c hc (y n) (r n) i).mono fun t ht => congrArg (fun a => a*v t) ht)).symm
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_PaletteDensity
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglesNontrivial _root_.OAI.EuclideanFiveColor.angularMeasure_nullSingleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory Filter Topology
namespace EuclideanFiveColor
lemma weak_strong_disjoint {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : ℕ → X → ℝ} {b : X → ℝ} {G : ℕ → X × Y → ℝ} {g : X × Y → ℝ}
    (hF : ∀ n, Measurable (F n)) (hb : Measurable b)
    (hG : ∀ n, Measurable (G n)) (hg : Measurable g)
    (hFb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1)
    (hbb : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ 1)
    (hGb : ∀ n p, 0 ≤ G n p ∧ G n p ≤ 1)
    (hgb : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hw : ∀ v : X → ℝ, Integrable v μ →
      Tendsto (fun n => ∫ x, F n x*v x ∂μ) atTop (𝓝 (∫ x, b x*v x ∂μ)))
    (hs : Tendsto (fun n => ∫ p, ‖G n p-g p‖ ∂μ.prod ν) atTop (𝓝 0))
    (hz : ∀ n, ∀ᵐ p ∂μ.prod ν, F n p.1*G n p=0) :
    ∀ᵐ p ∂μ.prod ν, b p.1*g p=0 := by
  have hgi : Integrable g (μ.prod ν) := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (hgb p).1]; exact (hgb p).2)
  have hFi (n : ℕ) : Integrable (fun p : X × Y => F n p.1*g p) (μ.prod ν) := by
    apply Integrable.of_bound (((hF n).comp measurable_fst).mul hg).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖F n p.1*g p‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hFb n p.1).1 (hgb p).1)]
      exact (mul_le_of_le_one_left (hgb p).1 (hFb n p.1).2).trans (hgb p).2
  have hbi : Integrable (fun p : X × Y => b p.1*g p) (μ.prod ν) := by
    apply Integrable.of_bound ((hb.comp measurable_fst).mul hg).aestronglyMeasurable 1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbb] with p hp
    change ‖b p.1*g p‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.1 (hgb p).1)]
    exact (mul_le_of_le_one_left (hgb p).1 hp.2).trans (hgb p).2
  have herr (n : ℕ) : Integrable (fun p => ‖G n p-g p‖) (μ.prod ν) := by
    apply Integrable.of_bound ((hG n).sub hg).norm.aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      rw [norm_norm,Real.norm_eq_abs,abs_le]
      change -1 ≤ G n p-g p ∧ G n p-g p ≤ 1
      constructor <;> linarith [(hGb n p).1,(hGb n p).2,(hgb p).1,(hgb p).2]
  have hi0 : Tendsto (fun n => ∫ p, F n p.1*g p ∂μ.prod ν) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg fun p => mul_nonneg (hFb n p.1).1 (hgb p).1) _ hs
    intro n
    apply integral_mono_ae (hFi n) (herr n)
    filter_upwards [hz n] with p hp
    rw [Real.norm_eq_abs]
    calc
      F n p.1*g p = F n p.1*(g p-G n p) := by rw [mul_sub,hp,sub_zero]
      _ ≤ |g p-G n p| := by
        calc
          _ ≤ F n p.1*|g p-G n p| := mul_le_mul_of_nonneg_left (le_abs_self _) (hFb n p.1).1
          _ ≤ 1*|g p-G n p| := mul_le_mul_of_nonneg_right (hFb n p.1).2 (abs_nonneg _)
          _ = _ := one_mul _
      _ = |G n p-g p| := abs_sub_comm _ _
  let v : X → ℝ := fun x => ∫ y, g (x,y) ∂ν
  have hvi : Integrable v μ := hgi.integral_prod_left
  have hlim := hw v hvi
  have hconvert (f : X → ℝ) (hi : Integrable (fun p : X × Y => f p.1*g p) (μ.prod ν)) :
      (∫ p, f p.1*g p ∂μ.prod ν) = ∫ x, f x*v x ∂μ := by
    rw [integral_prod _ hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      exact integral_const_mul (f x) (fun y => g (x,y))
  have he0 : (∫ p, b p.1*g p ∂μ.prod ν)=0 := by
    have ht : Tendsto (fun n => ∫ p, F n p.1*g p ∂μ.prod ν) atTop
        (𝓝 (∫ p, b p.1*g p ∂μ.prod ν)) := by
      simpa only [hconvert b hbi,hconvert (F _) (hFi _)] using hlim
    exact tendsto_nhds_unique ht hi0
  exact (integral_eq_zero_iff_of_nonneg_ae
    ((Measure.quasiMeasurePreserving_fst.ae hbb).mono fun p hp => mul_nonneg hp.1 (hgb p).1) hbi).mp he0
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
include hc in
lemma colorIndicator_measurable (i : Fin k) : Measurable (colorIndicator c i) :=
  measurable_one.piecewise (measurableSet_eq_fun hc measurable_const) measurable_zero
lemma colorIndicator_bounds (i : Fin k) (z : ℂ) : 0 ≤ colorIndicator c i z ∧ colorIndicator c i z ≤ 1 := by
  simp only [colorIndicator]; split_ifs <;> norm_num
include hc in
lemma sample_pair_disjoint (hw : WeakColoring k c) {y : ℂ} {r : ℝ}
    (hy : TypicalSampling c y r) (i : Fin k) :
    ∀ᵐ p ∂angularMeasure.prod angularMeasure,
      sampleFn c y r i p.1*colorIndicator c i (angularSum y r p)=0 := by
  have h1 : ∀ᵐ p ∂angularMeasure.prod angularMeasure, Typical c (y+(r : ℂ)*direction p.1) :=
    Measure.quasiMeasurePreserving_fst.ae hy.2
  have h2 := (angularSum_quasiMeasurePreserving y hy.1.ne').ae (ae_density_actual c hc)
  filter_upwards [h1,h2] with p hp1 hp2
  by_cases ha : c (y+(r : ℂ)*direction p.1)=i
  · have hb : c (angularSum y r p) ≠ i := by
      intro hb
      have hdist : ‖(y+(r : ℂ)*direction p.1)-angularSum y r p‖=1 := by
        simp [angularSum]
      apply weak_density_proper c hc hw i hdist
      · simpa only [Typical,ha] using hp1
      · simpa only [hb] using hp2
    simp [sampleFn,colorIndicator,ha,hb]
  · simp [sampleFn,ha]
lemma trace_pair_disjoint (hw : WeakColoring k c) {x : ℂ} {b : TraceVector k}
    (hb : IsTrace c hc x b) (i : Fin k) :
    ∀ᵐ p ∂angularMeasure.prod angularMeasure,
      traceValue b i p.1*colorIndicator c i (angularSum x 1 p)=0 := by
  obtain ⟨y,r,ht,hy,hr,hweak⟩ := trace_realization_weakStar c hc hb
  have hbnd := trace_bounds c hc hb
  apply weak_strong_disjoint (F := fun n => sampleFn c (y n) (r n) i)
    (G := fun n p => colorIndicator c i (angularSum (y n) (r n) p))
    (fun n => sampleFn_measurable c hc (y n) (r n) i) (Lp.stronglyMeasurable _).measurable
    (fun n => (colorIndicator_measurable c hc i).comp (angularSum_measurable _ _))
    ((colorIndicator_measurable c hc i).comp (angularSum_measurable _ _))
    (fun n t => ⟨sampleFn_nonneg c _ _ _ t,sampleFn_le_one c _ _ _ t⟩)
    (Eventually.and (hbnd.1 i) (hbnd.2.1 i))
    (fun n p => colorIndicator_bounds c i _) (fun p => colorIndicator_bounds c i _)
    (hweak i) (angularSum_tendsto_L1 hr hy (colorIndicator_measurable c hc i) (colorIndicator_bounds c i))
    (fun n => sample_pair_disjoint c hc hw (ht n) i)
lemma palette_first_exclusion (hw : WeakColoring k c) (x : ℂ) (i : Fin k) :
    ∀ᵐ p ∂angularMeasure.prod angularMeasure,
      p.1 ∈ paletteSet c hc x i → c (angularSum x 1 p) ≠ i := by
  have hall : ∀ᵐ p ∂angularMeasure.prod angularMeasure, ∀ b ∈ paletteGenerators c hc x i,
      traceValue b.1 i p.1*colorIndicator c i (angularSum x 1 p)=0 :=
    (ae_ball_iff (paletteGenerators_countable c hc x i)).mpr
      (fun b _ => trace_pair_disjoint c hc hw b.2 i)
  filter_upwards [hall] with p hp
  intro hm he
  obtain ⟨b,hb,hpos⟩ := Set.mem_iUnion₂.mp hm
  have hzero := hp b hb
  have hval : colorIndicator c i (angularSum x 1 p)=1 := by simp [colorIndicator,he]
  rw [hval,mul_one] at hzero
  exact (show 0 < traceValue b.1 i p.1 from hpos).ne' hzero
end EuclideanFiveColor

end

noncomputable section
open MeasureTheory Set
namespace EuclideanFiveColor
lemma angleMk_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving ((↑) : ℝ → Angles) volume angularMeasure := by
  have hm : Measurable ((↑) : ℝ → Angles) := (AddCircle.measurePreserving_mk (2*Real.pi) 0).measurable
  refine ⟨hm,Measure.AbsolutelyContinuous.mk (fun A hA hz => ?_)⟩
  rw [Measure.map_apply hm hA]
  have hzv : (volume : Measure Angles) A=0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply]
    change ENNReal.ofReal (2*Real.pi) * angularMeasure A=0
    rw [hz,mul_zero]
  have hh (n : ℤ) : volume (((↑) : ℝ → Angles) ⁻¹' A ∩
      Ioc (n • (2*Real.pi)) ((n+1) • (2*Real.pi)))=0 := by
    have h := (AddCircle.measurePreserving_mk (2*Real.pi) (n • (2*Real.pi))).quasiMeasurePreserving.preimage_null hzv
    rw [Measure.restrict_apply' measurableSet_Ioc] at h
    simpa only [add_zsmul,one_zsmul] using h
  have hcov := iUnion_Ioc_zsmul (by positivity : 0 < 2*Real.pi)
  have he : ((↑) : ℝ → Angles) ⁻¹' A = ⋃ n : ℤ,
      ((↑) : ℝ → Angles) ⁻¹' A ∩ Ioc (n • (2*Real.pi)) ((n+1) • (2*Real.pi)) := by
    rw [← inter_iUnion,hcov,inter_univ]
  rw [he]
  exact measure_iUnion_null hh
lemma anglePair_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => ((p.1 : Angles),(p.2 : Angles)))
      volume (angularMeasure.prod angularMeasure) := by
  exact QuasiMeasurePreserving.prodMap angleMk_quasiMeasurePreserving
    angleMk_quasiMeasurePreserving
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma volume_image_bound {F : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} {K : ℝ≥0}
    (hF : LipschitzWith K (s.domRestrict F)) (A : Set (ℝ × ℝ)) (hA : A ⊆ s) :
    volume (F '' A) ≤ (K : ENNReal)^2 * volume A := by
  let B : Set s := Subtype.val ⁻¹' A
  have he1 : (s.domRestrict F) '' B = F '' A := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z.1,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hA hz⟩,hz,rfl⟩
  have he2 : Subtype.val '' B = A := by
    ext z
    exact ⟨fun ⟨q,hq,he⟩ => he ▸ hq,fun hz => ⟨⟨z,hA hz⟩,hz,rfl⟩⟩
  have hi := (isometry_subtype_coe : Isometry (Subtype.val : s → ℝ × ℝ)).hausdorffMeasure_image
    (Or.inl (by norm_num : (0 : ℝ)≤2)) B
  have ha := hF.hausdorffMeasure_image_le (by norm_num : (0 : ℝ)≤2) B
  rw [he1,hausdorffMeasure_prod_real,ENNReal.rpow_two] at ha
  rw [he2,hausdorffMeasure_prod_real] at hi
  rwa [← hi] at ha
lemma flatDensityZero_prod {D : Set ℝ} {t u : ℝ} (hD : LineDensityZero D t) :
    FlatDensityZero (D ×ˢ univ) (t,u) := by
  have h := hD.const_mul 2
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  rw [← closedBall_prod_same,prod_inter_prod,univ_inter,Measure.volume_eq_prod]
  simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]
  change 2*(volume.real (D ∩ Metric.closedBall t r)/r) =
    volume.real (D ∩ Metric.closedBall t r)*(2*r)/r^2
  field_simp [hp.ne']
lemma tendsto_pos_mul_nhdsWithin {a : ℝ} (ha : 0<a) :
    Tendsto (fun r : ℝ => a*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos ha hr
lemma FlatDensityZero.image {D s : Set (ℝ × ℝ)} {p : ℝ × ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    {K L : ℝ≥0} (hD : FlatDensityZero D p) (hps : p ∈ s)
    (hF : LipschitzWith K (s.domRestrict F)) (hA : AntilipschitzWith L (s.domRestrict F))
    (hL : 0 < L) : FlatDensityZero (F '' (D ∩ s)) (F p) := by
  have h := (hD.comp (tendsto_pos_mul_nhdsWithin (show 0 < (L : ℝ) from hL))).const_mul
    ((K : ℝ)^2*(L : ℝ)^2)
  simp only [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun r => div_nonneg measureReal_nonneg (sq_nonneg r)) _ h
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  let E : Set (ℝ × ℝ) := D ∩ s ∩ Metric.closedBall p ((L : ℝ)*r)
  have he : F '' (D ∩ s) ∩ Metric.closedBall (F p) r ⊆ F '' E := by
    rintro z ⟨⟨q,hq,rfl⟩,hz⟩
    refine ⟨q,⟨hq,?_⟩,rfl⟩
    exact (hA.le_mul_dist ⟨q,hq.2⟩ ⟨p,hps⟩).trans
      (mul_le_mul_of_nonneg_left hz L.2)
  have hm := (measure_mono he).trans (volume_image_bound hF E (fun q hq => hq.1.2))
  have hsub : E ⊆ D ∩ Metric.closedBall p ((L : ℝ)*r) := fun q hq => ⟨hq.1.1,hq.2⟩
  have hfin : volume (D ∩ Metric.closedBall p ((L : ℝ)*r)) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top (measure_mono inter_subset_right)
  have hm' := hm.trans (mul_le_mul (le_refl _) (measure_mono hsub) bot_le bot_le)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hfin) hm'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at hreal
  calc
    _ ≤ (K : ℝ)^2*volume.real (D ∩ Metric.closedBall p ((L : ℝ)*r))/r^2 :=
      div_le_div_of_nonneg_right hreal (sq_nonneg r)
    _ = _ := by
      change _ = ((K : ℝ)^2*(L : ℝ)^2)*
        (volume.real (D ∩ Metric.closedBall p ((L : ℝ)*r))/((L : ℝ)*r)^2)
      have hLr : (L : ℝ) ≠ 0 := ne_of_gt hL
      field_simp [hp.ne',hLr]
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma FlatDensityZero.of_locally_le {A B s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hb : FlatDensityZero B p) (hs : s ∈ 𝓝 p) (hAB : (A ∩ s : Set (ℝ × ℝ)) ≤ᵐ[volume] B) :
    FlatDensityZero A p := by
  obtain ⟨δ,hδ,hsδ⟩ := Metric.mem_nhds_iff.mp hs
  apply squeeze_zero' (Eventually.of_forall fun r => div_nonneg measureReal_nonneg (sq_nonneg r)) _ hb
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with r hr
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (isCompact_closedBall p r).measure_ne_top (measure_mono inter_subset_right)
  · apply measure_mono_ae
    filter_upwards [hAB] with q hq
    intro hqa
    exact ⟨hq ⟨hqa.1,hsδ (Metric.closedBall_subset_ball hr hqa.2)⟩,hqa.2⟩
lemma FlatDensityZero.transport {A D s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {F : ℝ × ℝ → ℝ × ℝ} {K L : ℝ≥0} (hD : FlatDensityZero D p)
    (hps : p ∈ s) (hs : F '' s ∈ 𝓝 (F p))
    (hF : LipschitzWith K (s.domRestrict F)) (hA : AntilipschitzWith L (s.domRestrict F))
    (hL : 0 < L) (hAD : (F ⁻¹' A ∩ s : Set (ℝ × ℝ)) ≤ᵐ[volume] D) : FlatDensityZero A (F p) := by
  let N := (F ⁻¹' A ∩ s) \ D
  have hN : volume N=0 := measure_eq_zero_iff_ae_notMem.mpr (hAD.mono fun q hq h => h.2 (hq h.1))
  have himg : volume (F '' N)=0 := by
    apply le_antisymm _ (zero_le : (0 : ENNReal) ≤ volume (F '' N))
    simpa only [hN,mul_zero] using volume_image_bound hF N (fun q hq => hq.1.2)
  apply (hD.image hps hF hA hL).of_locally_le hs
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp himg] with q hq
  rintro ⟨hqa,⟨t,ht,rfl⟩⟩
  by_cases hd : t ∈ D
  · exact ⟨t,⟨hd,ht⟩,rfl⟩
  · exact (hq ⟨t,⟨⟨hqa,ht⟩,hd⟩,rfl⟩).elim
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
lemma circleSum_one_lipschitz : LipschitzWith 2 (circleSum 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h₁ := realDirection_lipschitz.dist_le_mul a.1 b.1
  have h₂ := realDirection_lipschitz.dist_le_mul a.2 b.2
  have h := dist_add_add_le (Real.cos a.1,Real.sin a.1) (Real.cos a.2,Real.sin a.2)
    (Real.cos b.1,Real.sin b.1) (Real.cos b.2,Real.sin b.2)
  have he (p : RealPlane) : circleSum 1 p =
      (Real.cos p.1,Real.sin p.1)+(Real.cos p.2,Real.sin p.2) := by simp [circleSum]
  rw [he a,he b]
  norm_num only [NNReal.coe_ofNat,NNReal.coe_one,one_mul] at *
  have ha : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hb : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
  linarith
lemma circleSum_densityZero {D : Set ℝ} {A : Set RealPlane} {t u : ℝ} (x : RealPlane)
    (hD : LineDensityZero D t) (hu : Real.sin (u-t) ≠ 0)
    (hAD : ∀ᵐ q : RealPlane ∂volume, x+circleSum 1 q ∈ A → q.1 ∈ D) :
    FlatDensityZero A (x+circleSum 1 (t,u)) := by
  let F : RealPlane → RealPlane := fun q => x+circleSum 1 q
  have hreg : (1 : ℝ)*Real.sin (u-t) ≠ 0 := by simpa only [one_mul] using hu
  obtain ⟨s,hso,hps,K,hK⟩ := circleSum_local_antilipschitz (r := 1) (p := (t,u)) hreg
  have ha : AntilipschitzWith (K+1) (s.domRestrict F) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    have h := hK.le_mul_dist a b
    simp only [domRestrict] at h
    simp only [domRestrict,F,dist_add_left,NNReal.coe_add,NNReal.coe_one]
    nlinarith [dist_nonneg (x := circleSum 1 a.1) (y := circleSum 1 b.1)]
  let L := circleSumDerivEquiv (r := 1) (p := (t,u)) hreg
  have hd : HasStrictFDerivAt F (L : RealPlane →L[ℝ] RealPlane) (t,u) :=
    (circleSum_strict 1 (t,u)).const_add x
  have him : F '' s ∈ 𝓝 (F (t,u)) := by
    rw [← hd.map_nhds_eq_of_equiv]
    exact image_mem_map (hso.mem_nhds hps)
  have hl : LipschitzWith 2 F := LipschitzWith.of_dist_le_mul fun a b => by
    simpa only [F,dist_add_left] using circleSum_one_lipschitz.dist_le_mul a b
  apply (flatDensityZero_prod hD).transport hps him
    (show LipschitzWith 2 (s.domRestrict F) from fun a b => hl a.1 b.1) ha (by positivity)
  filter_upwards [hAD] with q hq
  rintro ⟨hm,_⟩
  exact ⟨hq hm,mem_univ _⟩
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma complex_ball_flat_ball {z w : ℂ} {r : ℝ} (h : w ∈ Metric.closedBall z r) :
    Complex.equivRealProdCLM w ∈ Metric.closedBall (Complex.equivRealProdCLM z) r := by
  rw [Metric.mem_closedBall,dist_eq_norm] at h ⊢
  change max ‖w.re-z.re‖ ‖w.im-z.im‖ ≤ r
  simpa only [Real.norm_eq_abs,Complex.sub_re,Complex.sub_im] using
    max_le ((Complex.abs_re_le_norm (w-z)).trans h) ((Complex.abs_im_le_norm (w-z)).trans h)
lemma flat_to_complex_densityZero {A : Set ℂ} {z : ℂ}
    (h : FlatDensityZero (Complex.equivRealProdCLM.symm ⁻¹' A) (Complex.equivRealProdCLM z)) :
    Tendsto (fun r : ℝ => volume (A ∩ Metric.closedBall z r)/volume (Metric.closedBall z r))
      (𝓝[>] 0) (𝓝 (0 : ENNReal)) := by
  have ht := h.const_mul (Real.pi)⁻¹
  simp only [mul_zero] at ht
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  simp only [ENNReal.ofReal_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  let B := Complex.equivRealProdCLM.symm ⁻¹' A ∩ Metric.closedBall (Complex.equivRealProdCLM z) r
  have hm : volume (A ∩ Metric.closedBall z r) ≤ (volume : Measure (ℝ × ℝ)) B := by
    apply (measure_mono (t := Complex.equivRealProdCLM ⁻¹' B) ?_).trans
      (Complex.volume_preserving_equiv_real_prod.measure_preimage_le B)
    intro w hw
    exact ⟨by simpa only [Set.mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hw.1,complex_ball_flat_ball hw.2⟩
  have hfin : (volume : Measure (ℝ × ℝ)) B ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top (measure_mono inter_subset_right)
  have hfinA : volume (A ∩ Metric.closedBall z r) ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall z r).measure_ne_top
    (measure_mono (s := A ∩ Metric.closedBall z r) inter_subset_right)
  apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top hfinA
    (Metric.measure_closedBall_pos volume z hp).ne') ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_div,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hp.le,ENNReal.coe_toReal,NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ volume.real B/(r^2*Real.pi) := div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hm) (by positivity)
    _ = _ := by dsimp [B]; ring
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma ae_lineDensityZero_compl {D : Set ℝ} (hD : MeasurableSet D) :
    ∀ᵐ t : ℝ ∂volume, t ∈ D → LineDensityZero Dᶜ t := by
  have hh := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hD.compl
  filter_upwards [hh] with t ht htd
  rw [Set.indicator_of_notMem (show t ∉ Dᶜ from by simpa only [mem_compl_iff,not_not] using htd)] at ht
  have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp ht
  simp only [ENNReal.toReal_zero,Function.comp_def,ENNReal.toReal_div] at hreal
  have h := hreal.const_mul 2
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  rw [Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]
  change 2*(volume.real (Dᶜ ∩ Metric.closedBall t r)/(2*r)) = _
  field_simp
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma liftPalette_measurable (x : ℂ) (i : Fin k) : MeasurableSet (liftPalette c hc x i) :=
  (paletteSet_measurable c hc x i).preimage angleMk_quasiMeasurePreserving.measurable
lemma palette_spatial_densityZero (hw : WeakColoring k c) {x : ℂ} {i : Fin k} {t u : ℝ}
    (ht : LineDensityZero (liftPalette c hc x i)ᶜ t) (hu : Real.sin (u-t) ≠ 0) :
    Tendsto (fun r : ℝ => volume ({z | c z=i} ∩ Metric.closedBall (angularSum x 1 (angleChart (t,u))) r)/
      volume (Metric.closedBall (angularSum x 1 (angleChart (t,u))) r))
        (𝓝[>] 0) (𝓝 (0 : ENNReal)) := by
  apply flat_to_complex_densityZero
  have he := anglePair_quasiMeasurePreserving.ae (palette_first_exclusion c hc hw x i)
  have hAD : ∀ᵐ q : RealPlane ∂volume, Complex.equivRealProdCLM x+circleSum 1 q ∈
      Complex.equivRealProdCLM.symm ⁻¹' {z | c z=i} → q.1 ∈ (liftPalette c hc x i)ᶜ := by
    filter_upwards [he] with q hq hm hd
    apply hq hd
    change c (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM x+circleSum 1 q))=i at hm
    change c (angularSum x 1 (angleChart q))=i
    rwa [angularSum_chart]
  have hb := circleSum_densityZero (Complex.equivRealProdCLM x) ht hu hAD
  rwa [← circleSum_chart x 1 (t,u)] at hb
lemma palette_spatial_not_densityOne (hw : WeakColoring k c) {x : ℂ} {i : Fin k} {t u : ℝ}
    (ht : LineDensityZero (liftPalette c hc x i)ᶜ t) (hu : Real.sin (u-t) ≠ 0) :
    ¬ DensityOne {z | c z=i} (angularSum x 1 (angleChart (t,u))) := by
  intro hd
  exact zero_ne_one (tendsto_nhds_unique (palette_spatial_densityZero c hc hw ht hu) hd)
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma palette_sample_branch_exclusion (hw : WeakColoring k c) {x y : ℂ} {r : ℝ}
    (hy : TypicalSampling c y r) (i : Fin k) {I : Set ℝ} (hI : MeasurableSet I) {s t : ℝ → ℝ}
    (hq : Measure.QuasiMeasurePreserving s (volume.restrict I) volume)
    (hn : ∀ f ∈ I, Real.sin (t f-s f) ≠ 0)
    (he : ∀ f ∈ I, y+(r : ℂ)*direction (f : Angles)=angularSum x 1 (angleChart (s f,t f))) :
    ∀ᵐ f : ℝ ∂volume.restrict I,
      sampleFn c y r i (f : Angles)*(liftPalette c hc x i).indicator (fun _ => (1 : ℝ)) (s f)=0 := by
  have hd := hq.ae (ae_lineDensityZero_compl (liftPalette_measurable c hc x i))
  have ht := ae_restrict_of_ae (s := I) (angleMk_quasiMeasurePreserving.ae hy.2)
  filter_upwards [hd,ht,ae_restrict_mem hI] with f hfd hft hf
  by_cases hs : s f ∈ liftPalette c hc x i
  · have hzero := palette_spatial_not_densityOne c hc hw (hfd hs) (hn f hf)
    have hi : c (y+(r : ℂ)*direction (f : Angles)) ≠ i := by
      intro hi
      apply hzero
      rw [← he f hf]
      simpa only [Typical,hi] using hft
    simp only [sampleFn,ite_eq_right hi,zero_mul]
  · rw [indicator_of_notMem hs,mul_zero]
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_PaletteTransport
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd _root_.OAI.EuclideanFiveColor.anglesNontrivial _root_.OAI.EuclideanFiveColor.angularMeasure_nullSingleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
lemma angleRep_preserving (a : ℝ) :
    MeasurePreserving (fun t : Angles => (AddCircle.equivIoc (2*Real.pi) a t : ℝ))
      volume (volume.restrict (Ioc a (a+2*Real.pi))) :=
  (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc _)
lemma weak_lift_Ioc {F : ℕ → Angles → ℝ} {b : Angles → ℝ}
    (hw : ∀ v : Angles → ℝ, Integrable v angularMeasure →
      Tendsto (fun n => ∫ t, F n t*v t ∂angularMeasure) atTop (𝓝 (∫ t, b t*v t ∂angularMeasure)))
    (a : ℝ) (v : ℝ → ℝ) (hv : Integrable v (volume.restrict (Ioc a (a+2*Real.pi)))) :
    Tendsto (fun n => ∫ t in Ioc a (a+2*Real.pi), F n (t : Angles)*v t) atTop
      (𝓝 (∫ t in Ioc a (a+2*Real.pi), b (t : Angles)*v t)) := by
  let V : Angles → ℝ := AddCircle.liftIoc (2*Real.pi) a v
  have hvi : Integrable V (volume : Measure Angles) := (angleRep_preserving a).integrable_comp_of_integrable hv
  have hva : Integrable V angularMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle] at hvi
    exact (integrable_smul_measure (by positivity : ENNReal.ofReal (2*Real.pi) ≠ 0) (ENNReal.ofReal_ne_top)).mp hvi
  have h := (hw V hva).const_mul (2*Real.pi)
  have he (f : Angles → ℝ) : (∫ t in Ioc a (a+2*Real.pi), f (t : Angles)*v t) =
      (2*Real.pi)*(∫ t, f t*V t ∂angularMeasure) := by
    have hpre := AddCircle.integral_preimage (2*Real.pi) a (fun t => f t*V t)
    have hi : (∫ t in Ioc a (a+2*Real.pi), f (t : Angles)*v t) =
        ∫ t in Ioc a (a+2*Real.pi), f (t : Angles)*V (t : Angles) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      change f (t : Angles)*v t=f (t : Angles)*V (t : Angles)
      rw [show V (t : Angles)=v t from AddCircle.liftIoc_coe_apply ht]
    rw [hi,hpre,AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi),smul_eq_mul]
    rfl
  simpa only [← he] using h
lemma weak_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {b : X → ℝ}
    (hw : ∀ v : X → ℝ, Integrable v μ →
      Tendsto (fun n => ∫ t, F n t*v t ∂μ) atTop (𝓝 (∫ t, b t*v t ∂μ)))
    {I : Set X} (hI : MeasurableSet I) :
    ∀ v : X → ℝ, Integrable v (μ.restrict I) →
      Tendsto (fun n => ∫ t, F n t*v t ∂μ.restrict I) atTop
        (𝓝 (∫ t, b t*v t ∂μ.restrict I)) := by
  intro v hv
  have hvi : Integrable (I.indicator v) μ := (integrable_indicator_iff hI).mpr hv
  have h := hw (I.indicator v) hvi
  have he (f : X → ℝ) : (fun t => f t*I.indicator v t)=I.indicator (fun t => f t*v t) := by
    funext t
    by_cases ht : t ∈ I <;> simp [ht]
  simpa only [he,integral_indicator hI] using h
lemma weak_lift_set {F : ℕ → Angles → ℝ} {b : Angles → ℝ}
    (hw : ∀ v : Angles → ℝ, Integrable v angularMeasure →
      Tendsto (fun n => ∫ t, F n t*v t ∂angularMeasure) atTop (𝓝 (∫ t, b t*v t ∂angularMeasure)))
    {I : Set ℝ} (hI : MeasurableSet I) {a : ℝ} (hIa : I ⊆ Ioc a (a+2*Real.pi)) :
    ∀ v : ℝ → ℝ, Integrable v (volume.restrict I) →
      Tendsto (fun n => ∫ t in I, F n (t : Angles)*v t) atTop
        (𝓝 (∫ t in I, b (t : Angles)*v t)) := by
  have h := weak_restrict (weak_lift_Ioc hw a) hI
  simpa only [Measure.restrict_restrict hI,inter_eq_left.mpr hIa] using h
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology
namespace EuclideanFiveColor
lemma weak_strong_disjoint_single {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {F : ℕ → X → ℝ} {b : X → ℝ} {G : ℕ → X → ℝ} {g : X → ℝ}
    (hF : ∀ n, Measurable (F n)) (hb : Measurable b)
    (hG : ∀ n, Measurable (G n)) (hg : Measurable g)
    (hFb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1)
    (hbb : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ 1)
    (hGb : ∀ n p, 0 ≤ G n p ∧ G n p ≤ 1)
    (hgb : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hw : ∀ v : X → ℝ, Integrable v μ →
      Tendsto (fun n => ∫ x, F n x*v x ∂μ) atTop (𝓝 (∫ x, b x*v x ∂μ)))
    (hs : Tendsto (fun n => ∫ p, ‖G n p-g p‖ ∂μ) atTop (𝓝 0))
    (hz : ∀ n, ∀ᵐ p ∂μ, F n p*G n p=0) :
    ∀ᵐ p ∂μ, b p*g p=0 := by
  have hgi : Integrable g (μ) := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (hgb p).1]; exact (hgb p).2)
  have hFi (n : ℕ) : Integrable (fun p : X => F n p*g p) (μ) := by
    apply Integrable.of_bound ((hF n).mul hg).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖F n p*g p‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hFb n p).1 (hgb p).1)]
      exact (mul_le_of_le_one_left (hgb p).1 (hFb n p).2).trans (hgb p).2
  have hbi : Integrable (fun p : X => b p*g p) (μ) := by
    apply Integrable.of_bound (hb.mul hg).aestronglyMeasurable 1
    filter_upwards [hbb] with p hp
    change ‖b p*g p‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.1 (hgb p).1)]
    exact (mul_le_of_le_one_left (hgb p).1 hp.2).trans (hgb p).2
  have herr (n : ℕ) : Integrable (fun p => ‖G n p-g p‖) (μ) := by
    apply Integrable.of_bound ((hG n).sub hg).norm.aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      rw [norm_norm,Real.norm_eq_abs,abs_le]
      change -1 ≤ G n p-g p ∧ G n p-g p ≤ 1
      constructor <;> linarith [(hGb n p).1,(hGb n p).2,(hgb p).1,(hgb p).2]
  have hi0 : Tendsto (fun n => ∫ p, F n p*g p ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg fun p => mul_nonneg (hFb n p).1 (hgb p).1) _ hs
    intro n
    apply integral_mono_ae (hFi n) (herr n)
    filter_upwards [hz n] with p hp
    rw [Real.norm_eq_abs]
    calc
      F n p*g p = F n p*(g p-G n p) := by rw [mul_sub,hp,sub_zero]
      _ ≤ |g p-G n p| := by
        calc
          _ ≤ F n p*|g p-G n p| := mul_le_mul_of_nonneg_left (le_abs_self _) (hFb n p).1
          _ ≤ 1*|g p-G n p| := mul_le_mul_of_nonneg_right (hFb n p).2 (abs_nonneg _)
          _ = _ := one_mul _
      _ = |G n p-g p| := abs_sub_comm _ _
  have he0 : (∫ p, b p*g p ∂μ)=0 := tendsto_nhds_unique (hw g hgi) hi0
  exact (integral_eq_zero_iff_of_nonneg_ae
    (hbb.mono fun p hp => mul_nonneg hp.1 (hgb p).1) hbi).mp he0
lemma weak_strong_disjoint_single_eventual {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {F : ℕ → X → ℝ} {b : X → ℝ} {G : ℕ → X → ℝ} {g : X → ℝ}
    (hF : ∀ n, Measurable (F n)) (hb : Measurable b)
    (hG : ∀ n, Measurable (G n)) (hg : Measurable g)
    (hFb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1)
    (hbb : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ 1)
    (hGb : ∀ n p, 0 ≤ G n p ∧ G n p ≤ 1)
    (hgb : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hw : ∀ v : X → ℝ, Integrable v μ →
      Tendsto (fun n => ∫ x, F n x*v x ∂μ) atTop (𝓝 (∫ x, b x*v x ∂μ)))
    (hs : Tendsto (fun n => ∫ p, ‖G n p-g p‖ ∂μ) atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, ∀ᵐ p ∂μ, F n p*G n p=0) :
    ∀ᵐ p ∂μ, b p*g p=0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hz
  exact weak_strong_disjoint_single (fun n => hF (n+N)) hb (fun n => hG (n+N)) hg
    (fun n => hFb (n+N)) hbb (fun n => hGb (n+N)) hgb
    (fun v hv => (tendsto_add_atTop_iff_nat N).mpr (hw v hv))
    ((tendsto_add_atTop_iff_nat N).mpr hs) (fun n => hN _ (Nat.le_add_left N n))
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma palette_trace_branch (hw : WeakColoring k c) {x z : ℂ} {t u a : ℝ}
    (h : Real.sin (u-t) ≠ 0) {P : Set CircleParameter} {I : Set ℝ} {K : ℝ≥0}
    (hP : P ∈ 𝓝 (samplingParameter x z 1))
    (hI : MeasurableSet I) (hIa : I ⊆ Ioc a (a+2*Real.pi))
    (hA : ∀ q ∈ P, AntilipschitzWith K (I.domRestrict (fun v => circleEndpoint h (q,v))))
    (hB : ∀ q ∈ P, ∀ v ∈ I, circleTarget (q,v) ∈ (circleInverseHomeo h).target ∧
      Real.sin ((circleInverse h (circleTarget (q,v))).2-(circleInverse h (circleTarget (q,v))).1) ≠ 0 ∧
      circleEndpoint h (q,v) ∈ Metric.closedBall t 1)
    {b : TraceVector k} (hb : IsTrace c hc z b) (i : Fin k) :
    ∀ᵐ f : ℝ ∂volume.restrict I, traceValue b i (f : Angles)*
      (liftPalette c hc x i).indicator (fun _ => (1 : ℝ)) (circleEndpoint h (samplingParameter x z 1,f))=0 := by
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono (hIa.trans Ioc_subset_Icc_self)).trans_lt isCompact_Icc.measure_lt_top))
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall t 1)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall t 1).measure_lt_top.ne
  have hp : samplingParameter x z 1 ∈ P := mem_of_mem_nhds hP
  obtain ⟨y,r,hy,hyt,hrt,hwt⟩ := trace_realization_weakStar c hc hb
  let p : ℕ → CircleParameter := fun n => samplingParameter x (y n) (r n)
  let p₀ := samplingParameter x z 1
  let T : ℕ → ℝ → ℝ := fun n f => circleEndpoint h (p n,f)
  let S : ℝ → ℝ := fun f => circleEndpoint h (p₀,f)
  have hpt : Tendsto p atTop (𝓝 p₀) := samplingParameter_tendsto hyt hrt
  have hpn : ∀ᶠ n in atTop, p n ∈ P := hpt hP
  have hTm (n : ℕ) : Measurable (T n) :=
    (circleEndpoint_measurable h).comp (measurable_const.prodMk measurable_id)
  have hSm : Measurable S := (circleEndpoint_measurable h).comp (measurable_const.prodMk measurable_id)
  let D := liftPalette c hc x i
  have hDm : MeasurableSet D := liftPalette_measurable c hc x i
  have hDind : Measurable (D.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hDm
  have hs : Tendsto (fun n => ∫ f in I, ‖D.indicator (fun _ => (1 : ℝ)) (T n f)-
      D.indicator (fun _ => (1 : ℝ)) (S f)‖) atTop (𝓝 0) := by
    apply line_indicator_pullback_L1 hTm hSm (isCompact_closedBall t 1) hDm
    · exact hpn.mono fun n hn => hA (p n) hn
    · exact hA p₀ hp
    · exact hpn.mono fun n hn f hf => (hB (p n) hn f hf).2.2
    · exact fun f hf => (hB p₀ hp f hf).2.2
    · filter_upwards [ae_restrict_mem hI] with f hf
      exact ((circleInverse_continuousAt h (hB p₀ hp f hf).1).fst.comp
        circleTarget_continuous.continuousAt).tendsto.comp (hpt.prodMk_nhds tendsto_const_nhds)
  have hz : ∀ᶠ n in atTop, ∀ᵐ f : ℝ ∂volume.restrict I,
      sampleFn c (y n) (r n) i (f : Angles)*D.indicator (fun _ => (1 : ℝ)) (T n f)=0 := by
    filter_upwards [hpn] with n hn
    exact palette_sample_branch_exclusion c hc hw (hy n) i hI
      (line_antilipschitz_qmp (hTm n) (hA (p n) hn))
      (fun f hf => (hB (p n) hn f hf).2.1)
      (fun f hf => circleInverse_sampling h (hB (p n) hn f hf).1)
  have hbb : ∀ᵐ f : ℝ ∂volume.restrict I, 0 ≤ traceValue b i (f : Angles) ∧ traceValue b i (f : Angles) ≤ 1 :=
    ae_restrict_of_ae (angleMk_quasiMeasurePreserving.ae
      (((trace_bounds c hc hb).1 i).and ((trace_bounds c hc hb).2.1 i)))
  have hgi (f : ℝ) : 0 ≤ D.indicator (fun _ => (1 : ℝ)) f ∧ D.indicator (fun _ => (1 : ℝ)) f ≤ 1 := by
    by_cases hf : f ∈ D <;> simp [hf]
  exact weak_strong_disjoint_single_eventual
    (fun n => (sampleFn_measurable c hc (y n) (r n) i).comp angleMk_quasiMeasurePreserving.measurable)
    ((Lp.stronglyMeasurable (traceValue b i)).measurable.comp angleMk_quasiMeasurePreserving.measurable)
    (fun n => hDind.comp (hTm n)) (hDind.comp hSm)
    (fun n f => ⟨sampleFn_nonneg c _ _ _ _,sampleFn_le_one c _ _ _ _⟩) hbb
    (fun n f => hgi (T n f)) (fun f => hgi (S f))
    (weak_lift_set (hwt i) hI hIa) hs hz
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma palette_branch_local (hw : WeakColoring k c) {x z : ℂ} {t u a : ℝ}
    (h : Real.sin (u-t) ≠ 0)
    (he : circleTarget (samplingParameter x z 1,a)=circleSum 1 (t,u))
    (ha : Real.sin (a-u) ≠ 0) :
    ∃ I : Set ℝ, IsOpen I ∧ a ∈ I ∧ ∀ i : Fin k,
      ∀ᵐ f : ℝ ∂volume.restrict I,
        f ∈ liftPalette c hc z i → circleEndpoint h (samplingParameter x z 1,f) ∉ liftPalette c hc x i := by
  obtain ⟨P,I,hP,hp,hI,haI,hIa,K,hA,hB⟩ := circleEndpoint_good_neighborhood h he rfl ha
  refine ⟨I,hI,haI,fun i => ?_⟩
  have ht : ∀ᵐ f : ℝ ∂volume.restrict I, ∀ b ∈ paletteGenerators c hc z i,
      traceValue b.1 i (f : Angles)*(liftPalette c hc x i).indicator (fun _ => (1 : ℝ))
        (circleEndpoint h (samplingParameter x z 1,f))=0 := by
    apply (ae_ball_iff (paletteGenerators_countable c hc z i)).mpr
    intro b _
    exact palette_trace_branch c hc hw h (hP.mem_nhds hp) hI.measurableSet hIa hA hB b.2 i
  filter_upwards [ht] with f hf hfm hxs
  obtain ⟨b,hb,hbf⟩ := mem_iUnion₂.mp (show (f : Angles) ∈ paletteSet c hc z i from hfm)
  have hz := hf b hb
  rw [indicator_of_mem hxs,mul_one] at hz
  exact (ne_of_gt hbf) hz
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
namespace EuclideanFiveColor
lemma circleInverse_left {t u : ℝ} (h : Real.sin (u-t) ≠ 0) {q : RealPlane}
    (hq : q ∈ (circleInverseHomeo h).source) : circleInverse h (circleSum 1 q)=q := by
  have ht : circleSum 1 q ∈ (circleInverseHomeo h).target := (circleInverseHomeo h).map_source hq
  rw [circleInverse_eq h ht]
  exact (circleInverseHomeo h).left_inv hq
lemma circleEndpoint_eventuallyEq {x z : ℂ} {a : ℝ} {s t : ℝ → ℝ}
    (hs : ContinuousAt s a) (ht : ContinuousAt t a) (h : Real.sin (t a-s a) ≠ 0)
    (he : ∀ᶠ f in 𝓝 a, circleTarget (samplingParameter x z 1,f)=circleSum 1 (s f,t f)) :
    ∀ᶠ f in 𝓝 a, circleEndpoint h (samplingParameter x z 1,f)=s f := by
  have hp : (s a,t a) ∈ (circleInverseHomeo h).source :=
    (show HasStrictFDerivAt (circleSum 1)
      (circleSumDerivEquiv (r := 1) (p := (s a,t a)) (by simpa only [one_mul] using h) : RealPlane →L[ℝ] RealPlane)
      (s a,t a) from circleSum_strict 1 (s a,t a)).mem_toOpenPartialHomeomorph_source
  have hf := (hs.prodMk ht) ((circleInverseHomeo h).open_source.mem_nhds hp)
  filter_upwards [hf,he] with f hf he
  simp only [circleEndpoint,he,circleInverse_left h hf]
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
namespace EuclideanFiveColor
lemma ae_of_locally_ae {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) {S : Set X} {P : X → Prop}
    (h : ∀x∈S,∃U : Set X,IsOpen U ∧ x∈U ∧ ∀ᵐy∂μ,y∈U → P y) :
    ∀ᵐx∂μ,x∈S → P x := by
  choose U ho hm ha using fun x : S => h x x.2
  obtain ⟨T,hT,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U ho
    (by intro x hx; exact mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩)
  have hh : ∀ᵐy∂μ,∀x∈T,y∈U x → P y := (ae_ball_iff hT).mpr (fun x _ => ha x)
  filter_upwards [hh] with y hy hs
  obtain ⟨x,hx,hyU⟩ := mem_iUnion₂.mp (hcov hs)
  exact hy x hx hyU
lemma ae_restrict_of_locally_ae {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {S : Set X} {P : X → Prop}
    (hS : MeasurableSet S)
    (h : ∀x∈S,∃U : Set X,IsOpen U ∧ x∈U ∧ ∀ᵐy∂μ.restrict U,P y) :
    ∀ᵐx∂μ.restrict S,P x := by
  apply (ae_restrict_iff' hS).mpr
  apply ae_of_locally_ae μ
  intro x hx
  obtain ⟨U,hU,hxU,ha⟩ := h x hx
  exact ⟨U,hU,hxU,(ae_restrict_iff' hU.measurableSet).mp ha⟩
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma palette_transport_real (hw : WeakColoring k c) {x z : ℂ} {U : Set ℝ} (hU : IsOpen U)
    {s t : ℝ → ℝ} (hs : ContinuousOn s U) (ht : ContinuousOn t U)
    (hnp : ∀ a ∈ U, Real.sin (t a-s a) ≠ 0)
    (hss : ∀ a ∈ U, Real.sin (a-t a) ≠ 0)
    (he : ∀ a ∈ U, circleTarget (samplingParameter x z 1,a)=circleSum 1 (s a,t a)) (i : Fin k) :
    ∀ᵐ f : ℝ ∂volume.restrict U, f ∈ liftPalette c hc z i → s f ∉ liftPalette c hc x i := by
  apply ae_restrict_of_locally_ae hU.measurableSet
  intro a ha
  obtain ⟨I,hI,haI,hb⟩ := palette_branch_local c hc hw (hnp a ha) (he a ha) (hss a ha)
  have heq := circleEndpoint_eventuallyEq (hs.continuousAt (hU.mem_nhds ha))
    (ht.continuousAt (hU.mem_nhds ha)) (hnp a ha)
    ((show ∀ᶠ f in 𝓝 a, f ∈ U from hU.mem_nhds ha).mono fun f hf => he f hf)
  obtain ⟨V,hV,hVo,haV⟩ := mem_nhds_iff.mp heq
  refine ⟨I ∩ V,hI.inter hVo,⟨haI,haV⟩,?_⟩
  have hb' := ae_restrict_of_ae_restrict_of_subset (s := I ∩ V) (t := I) inter_subset_left (hb i)
  filter_upwards [hb',ae_restrict_mem (hI.inter hVo).measurableSet] with f hf hfI
  rw [hV hfI.2] at hf
  exact hf
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set MeasureTheory
namespace EuclideanFiveColor
lemma endpoint_fiber_nonzero {x z : ℂ} {a ds dt : ℝ} {s t : ℝ → ℝ}
    (hs : HasDerivAt s ds a) (ht : HasDerivAt t dt a) (hds : ds ≠ 0)
    (hn : Real.sin (t a-s a) ≠ 0)
    (he : ∀ᶠ f in 𝓝 a, circleTarget (samplingParameter x z 1,f)=circleSum 1 (s f,t f)) :
    Real.sin (a-t a) ≠ 0 := by
  have hv : HasDerivAt (fun f => circleTarget (samplingParameter x z 1,f))
      (-Real.sin a,Real.cos a) a := by
    simpa only [circleTarget,samplingParameter,one_smul] using
      ((Real.hasDerivAt_cos a).prodMk (Real.hasDerivAt_sin a)).const_add (Complex.equivRealProdCLM (z-x))
  have hc₁ := (Real.hasDerivAt_cos (s a)).comp a hs
  have hc₂ := (Real.hasDerivAt_cos (t a)).comp a ht
  have hs₁ := (Real.hasDerivAt_sin (s a)).comp a hs
  have hs₂ := (Real.hasDerivAt_sin (t a)).comp a ht
  have hw : HasDerivAt (fun f => circleSum 1 (s f,t f))
      (-Real.sin (s a)*ds+-Real.sin (t a)*dt,Real.cos (s a)*ds+Real.cos (t a)*dt) a := by
    have h := (hc₁.add hc₂).prodMk (hs₁.add hs₂)
    convert h using 1; simp [circleSum,Function.comp_def]
  have hd := (hv.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)).unique hw
  have h₁ := congrArg Prod.fst hd
  have h₂ := congrArg Prod.snd hd
  dsimp only at h₁ h₂
  have hid : Real.sin (a-t a)=ds*Real.sin (s a-t a) := by
    rw [Real.sin_sub,Real.sin_sub]
    linear_combination -(Real.cos (t a))*h₁-(Real.sin (t a))*h₂
  rw [hid]
  apply mul_ne_zero hds
  rw [show s a-t a=-(t a-s a) by ring,Real.sin_neg,neg_ne_zero]
  exact hn
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma palette_smooth_transport (hw : WeakColoring k c) {x z : ℂ} {U : Set ℝ} (hU : IsOpen U)
    {s t ds dt : ℝ → ℝ} (hs : ∀ a ∈ U, HasDerivAt s (ds a) a)
    (ht : ∀ a ∈ U, HasDerivAt t (dt a) a) (hds : ∀ a ∈ U, ds a ≠ 0)
    (hnp : ∀ a ∈ U, Real.sin (t a-s a) ≠ 0)
    (he : ∀ a ∈ U, circleTarget (samplingParameter x z 1,a)=circleSum 1 (s a,t a)) (i : Fin k) :
    ∀ᵐ f : ℝ ∂volume.restrict U, f ∈ liftPalette c hc z i → s f ∉ liftPalette c hc x i := by
  apply palette_transport_real c hc hw hU (fun a ha => (hs a ha).continuousAt.continuousWithinAt)
    (fun a ha => (ht a ha).continuousAt.continuousWithinAt) hnp ?_ he i
  intro a ha
  exact endpoint_fiber_nonzero (hs a ha) (ht a ha) (hds a ha) (hnp a ha)
    ((show ∀ᶠ f in 𝓝 a, f ∈ U from hU.mem_nhds ha).mono fun f hf => he f hf)
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Set Filter Topology
namespace EuclideanFiveColor
lemma palette_transport_param {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) (hw : WeakColoring k c)
    {x z : ℂ} {a s t Da Ds Dt : ℝ → ℝ}
    (ha : ∀ r, HasDerivAt a (Da r) r) (hpos : ∀ r, (1/2 : ℝ) ≤ Da r)
    (hs : ∀ r, HasDerivAt s (Ds r) r) (ht : ∀ r, HasDerivAt t (Dt r) r)
    (hDs : ∀ r, Ds r ≠ 0) (hnp : ∀ r, Real.sin (t r-s r) ≠ 0)
    (he : ∀ r, circleTarget (samplingParameter x z 1,a r)=circleSum 1 (s r,t r)) (i : Fin k) :
    ∀ᵐ r : ℝ ∂volume, a r ∈ liftPalette c hc z i → s r ∉ liftPalette c hc x i := by
  let e := derivLowerOrderIso ha hpos
  have heq : ∀ r, e r=a r := fun _ => rfl
  have hinv : ∀ y, HasDerivAt e.symm (Da (e.symm y))⁻¹ y := by
    intro y
    apply HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (ha (e.symm y))
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (hpos _)))
    exact Filter.Eventually.of_forall fun r => by rw [← heq,e.apply_symm_apply]
  have h := palette_smooth_transport c hc hw (x := x) (z := z) isOpen_univ
    (s := s ∘ e.symm) (t := t ∘ e.symm)
    (fun y _ => (hs _).comp y (hinv y)) (fun y _ => (ht _).comp y (hinv y))
    (fun y _ => mul_ne_zero (hDs _) (inv_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num) (hpos _)))))
    (fun y _ => hnp _) (fun y _ => by simpa only [Function.comp_apply,← heq,e.apply_symm_apply] using he (e.symm y)) i
  rw [Measure.restrict_univ] at h
  have h' := (deriv_lower_qmp ha hpos).ae h
  simpa only [Function.comp_apply,← heq,e.symm_apply_apply] using h'
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set MeasureTheory
namespace EuclideanFiveColor
lemma sin_sixty_ne : Real.sin sixty ≠ 0 := by
  rw [sixty,Real.sin_pi_div_three]
  positivity
lemma sin_twice_sixty_ne : Real.sin (2*sixty) ≠ 0 := by
  rw [Real.sin_two_mul,sixty,Real.sin_pi_div_three,Real.cos_pi_div_three]
  positivity
lemma sixty_sum (x : ℂ) (a : ℝ) :
    circleTarget (samplingParameter x x 1,a)=circleSum 1 (a+sixty,a-sixty) := by
  simp only [circleTarget,samplingParameter,sub_self,map_zero,one_smul,zero_add]
  ext <;> simp only [circleSum,one_mul,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub]
  · rw [sixty,Real.cos_pi_div_three]
    ring
  · rw [sixty,Real.cos_pi_div_three]
    ring
end EuclideanFiveColor
end

noncomputable section
open Filter Topology Set MeasureTheory
namespace EuclideanFiveColor
lemma ae_angular_of_ae_line {p : Angles → Prop} (hp : MeasurableSet {t | p t})
    (h : ∀ᵐ t : ℝ ∂volume, p (t : Angles)) : ∀ᵐ t ∂angularMeasure, p t := by
  have hh : ∀ᵐ t ∂(volume : Measure Angles), p t := by
    rw [← (AddCircle.measurePreserving_mk (2*Real.pi) 0).map_eq]
    exact (ae_map_iff (AddCircle.measurePreserving_mk (2*Real.pi) 0).measurable.aemeasurable hp).mpr
      (ae_restrict_of_ae h)
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hh
  exact (Measure.ae_ennreal_smul_measure_iff (by positivity : ENNReal.ofReal (2*Real.pi) ≠ 0)).mp hh
end EuclideanFiveColor
end

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma palette_sixty_real (hw : WeakColoring k c) (x : ℂ) (i : Fin k) :
    ∀ᵐ f : ℝ ∂volume, f ∈ liftPalette c hc x i → f+sixty ∉ liftPalette c hc x i := by
  have h := palette_transport_real c hc hw (x := x) (z := x) isOpen_univ
    (s := fun a => a+sixty) (t := fun a => a-sixty)
    (continuous_id.add continuous_const).continuousOn (continuous_id.sub continuous_const).continuousOn
    (fun a _ => by
      rw [show (a-sixty)-(a+sixty)=-(2*sixty) by ring,Real.sin_neg,neg_ne_zero]
      exact sin_twice_sixty_ne)
    (fun a _ => by simpa only [sub_sub_cancel] using sin_sixty_ne)
    (fun a _ => sixty_sum x a) i
  simpa only [Measure.restrict_univ] using h
lemma palette_sixty (hw : WeakColoring k c) (x : ℂ) (i : Fin k) :
    ∀ᵐ f ∂angularMeasure, f ∈ paletteSet c hc x i → f+(sixty : Angles) ∉ paletteSet c hc x i := by
  apply ae_angular_of_ae_line
  · simpa only [imp_iff_not_or,Set.compl_def,Set.union_def,Set.preimage,Function.id_def,Set.mem_ofPred_eq] using (paletteSet_measurable c hc x i).compl.union
      (((paletteSet_measurable c hc x i).preimage (measurable_id.add_const (sixty : Angles))).compl)
  · simpa only [liftPalette,mem_preimage,AddCircle.coe_add] using palette_sixty_real c hc hw x i
end EuclideanFiveColor
end

end OAI
end

section
-- module Solutions.OAIQ5_T4.PlaneColoring_BinaryPalettes
attribute [-instance] _root_.OAI.EuclideanFiveColor.BoundedMeasurable.product_measurable_vadd
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory Filter Topology Set
namespace EuclideanFiveColor
variable {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c)
lemma binary_alternation (hw : WeakColoring k c) {x : ℂ} {i j : Fin k}
    (hb : BinaryCenter c hc x i j) :
    ∀ᵐ t ∂angularMeasure, (t+(sixty : Angles) ∈ paletteSet c hc x i ↔ t ∉ paletteSet c hc x i) ∧
      (t ∈ paletteSet c hc x j ↔ t ∉ paletteSet c hc x i) := by
  have hb' := (measurePreserving_add_right angularMeasure (sixty : Angles)).quasiMeasurePreserving.ae hb
  filter_upwards [hb,hb',palette_sixty c hc hw x i,palette_sixty c hc hw x j] with t h h' hi hj
  constructor
  · constructor
    · exact fun ht ht' => hi ht' ht
    · intro hnot
      exact h'.resolve_right (hj (h.resolve_left hnot))
  · constructor
    · intro ht ht'
      rcases h' with hpi | hpj
      · exact hi ht' hpi
      · exact hj ht hpj
    · exact h.resolve_left
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
namespace EuclideanFiveColor
lemma binary_cover_real {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) {x : ℂ} {i j : Fin k}
    (hb : BinaryCenter c hc x i j) :
    ∀ᵐ t : ℝ ∂volume, t ∈ liftPalette c hc x i ∨ t ∈ liftPalette c hc x j :=
  angleMk_quasiMeasurePreserving.ae hb
lemma binary_alternation_real {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) (hw : WeakColoring k c)
    {x : ℂ} {i j : Fin k} (hb : BinaryCenter c hc x i j) (φ : ℝ) :
    ∀ᵐ t : ℝ ∂volume, t+Real.pi/3+φ ∈ liftPalette c hc x i ↔ t+φ ∉ liftPalette c hc x i := by
  have h := angleMk_quasiMeasurePreserving.ae (binary_alternation c hc hw hb)
  have h' := (measurePreserving_add_right volume φ).quasiMeasurePreserving.ae h
  filter_upwards [h'] with t ht
  simpa only [liftPalette,mem_preimage,sixty,← AddCircle.coe_add,show t+φ+Real.pi/3=t+Real.pi/3+φ by ring] using ht.1
lemma alternating_twostep {A : Set ℝ} {κ : ℝ}
    (h : ∀ᵐ t : ℝ ∂volume, t+κ ∈ A ↔ t ∉ A) :
    ∀ᵐ t : ℝ ∂volume, t+2*κ ∈ A ↔ t ∈ A := by
  have h' := (measurePreserving_add_right volume κ).quasiMeasurePreserving.ae h
  filter_upwards [h,h'] with t ht ht'
  rw [show t+κ+κ=t+2*κ by ring] at ht'
  exact ht'.trans (not_congr ht) |>.trans not_not
lemma liftPalette_shift_periodic {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) (x : ℂ) (i : Fin k)
    (φ : ℝ) (n : ℤ) (t : ℝ) :
    t+(n : ℝ)*(2*Real.pi)+φ ∈ liftPalette c hc x i ↔ t+φ ∈ liftPalette c hc x i := by
  have he : ((t+(n : ℝ)*(2*Real.pi)+φ : ℝ) : Angles)=((t+φ : ℝ) : Angles) := by
    rw [show t+(n : ℝ)*(2*Real.pi)+φ=t+φ+n • (2*Real.pi) by rw [zsmul_eq_mul]; ring,
      AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]
  change ((t+(n : ℝ)*(2*Real.pi)+φ : ℝ) : Angles) ∈ paletteSet c hc x i ↔ ((t+φ : ℝ) : Angles) ∈ paletteSet c hc x i
  rw [he]
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
namespace EuclideanFiveColor
lemma binary_transport_invariant {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) (hw : WeakColoring k c)
    {x z : ℂ} {i j : Fin k} (hb : BinaryCenter c hc x i j) (hz : BinaryCenter c hc z i j)
    {d φ : ℝ} (hd : |d|<1/2) (hD : ∀ t, (1/2 : ℝ) ≤ 1+d*binaryB d t)
    (hxr : (z-x).re=d*Real.cos φ) (hxi : (z-x).im=d*Real.sin φ) :
    ∀ᵐ t : ℝ ∂volume, t+φ ∈ liftPalette c hc x i ↔ binaryCircleMap d t+φ ∈ liftPalette c hc x i := by
  have ha : ∀ r, HasDerivAt (fun t => binaryTarget d t+φ) (1+d*binaryB d (-r)) r :=
    fun r => (binaryTarget_hasDeriv hd r).add_const φ
  have hs : ∀ r, HasDerivAt (fun t : ℝ => t+φ) 1 r := fun r => (hasDerivAt_id r).add_const φ
  have ht : ∀ r, HasDerivAt (fun t => binaryOther d t+φ) (1+d*binaryB d r) r :=
    fun r => (binaryOther_hasDeriv hd r).add_const φ
  have hn : ∀ r, Real.sin ((binaryOther d r+φ)-(r+φ))≠0 := by
    intro r
    simpa only [add_sub_add_right_eq_sub] using binary_nonparallel hd r
  have hn' : ∀ r, Real.sin ((r+φ)-(binaryOther d r+φ))≠0 := by
    intro r
    rw [show (r+φ)-(binaryOther d r+φ)=-((binaryOther d r+φ)-(r+φ)) by ring,Real.sin_neg,neg_ne_zero]
    exact hn r
  have he := binary_geometry_rotated hd hxr hxi
  have he' : ∀ r, circleTarget (samplingParameter x z 1,binaryTarget d r+φ)=
      circleSum 1 (binaryOther d r+φ,r+φ) := by
    intro r
    rw [he r]
    simp only [circleSum,Prod.mk.injEq]
    constructor <;> ring
  have hp (l : Fin k) := palette_transport_param c hc hw ha (fun r => hD (-r)) hs ht
    (fun _ => one_ne_zero) hn he l
  have hp' (l : Fin k) := palette_transport_param c hc hw ha (fun r => hD (-r)) ht hs
    (fun r => ne_of_gt (lt_of_lt_of_le (by norm_num) (hD r))) hn' he' l
  have hpat := (deriv_lower_qmp ha (fun r => hD (-r))).ae (binary_cover_real c hc hz)
  have hpx := (measurePreserving_add_right volume φ).quasiMeasurePreserving.ae (binary_cover_real c hc hb)
  have hpx' := (deriv_lower_qmp ht hD).ae (binary_cover_real c hc hb)
  have hsame : ∀ᵐ t : ℝ ∂volume, t+φ ∈ liftPalette c hc x i ↔ binaryOther d t+φ ∈ liftPalette c hc x i := by
    filter_upwards [hpat,hpx,hpx',hp i,hp j,hp' i,hp' j] with t hy hx hx' hii hjj hi' hj'
    rcases hy with hy|hy
    · exact ⟨fun hx => False.elim (hii hy hx),fun hx => False.elim (hi' hy hx)⟩
    · exact ⟨fun _ => hx'.resolve_right (hj' hy),fun _ => hx.resolve_right (hjj hy)⟩
  let A : Set ℝ := {t | t+φ ∈ liftPalette c hc x i}
  have hA : ∀ᵐ t : ℝ ∂volume, t+Real.pi/3 ∈ A ↔ t ∉ A := binary_alternation_real c hc hw hb φ
  have hp2 := (deriv_lower_qmp (binaryCircleMap_hasDeriv_t hd) hD).ae (alternating_twostep hA)
  filter_upwards [hsame,hp2] with t ht hp2
  exact ht.trans hp2
end EuclideanFiveColor
end

noncomputable section
open Set Filter Topology MeasureTheory
namespace EuclideanFiveColor
lemma binary_centers_separated_oai {k : ℕ} (c : ℂ → Fin k) (hc : Measurable c) (hw : WeakColoring k c) :
    ∃ δ > 0, ∀ (x z : ℂ) (i j : Fin k), BinaryCenter c hc x i j → BinaryCenter c hc z i j →
      x ≠ z → δ ≤ dist x z := by
  obtain ⟨δ₁,hδ₁,hctrl⟩ := binary_dynamics_controls
  obtain ⟨δ₂,hδ₂,hfalse⟩ := binary_alternating_invariant_false
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro x z i j hx hz hne
  by_contra! hdδ
  let d := ‖z-x‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hdδ' : d < min δ₁ δ₂ := by simpa only [d,dist_eq_norm,norm_sub_rev] using hdδ
  obtain ⟨C,L,hC,hL,hB,hlo,hhi,hLip,hlarge,hadvance,hdispl,hKL,hda⟩ :=
    hctrl d hd (lt_min_iff.mp hdδ').1
  let φ := Complex.arg (z-x)
  let A : Set ℝ := {t | t+φ ∈ liftPalette c hc x i}
  apply hfalse d hd (lt_min_iff.mp hdδ').2 A
  · exact (liftPalette_measurable c hc x i).preimage (measurable_id.add_const φ)
  · exact liftPalette_shift_periodic c hc x i φ
  · exact binary_alternation_real c hc hw hx φ
  · apply binary_transport_invariant c hc hw hx hz (by rwa [abs_of_pos hd])
    · intro t
      simpa only [Nat.cast_zero,zero_mul,add_zero] using hlo 0 t
    · exact (Complex.norm_mul_cos_arg (z-x)).symm
    · exact (Complex.norm_mul_sin_arg (z-x)).symm
end EuclideanFiveColor
end

end OAI
end

theorem solution : type_of% @OAI.EuclideanFiveColor.binary_centers_separated_oai := @OAI.EuclideanFiveColor.binary_centers_separated_oai
