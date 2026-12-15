-- Prove2me | Definitions.hex_e6.hex_aa.Def_NCEntropy35
-- name    : NCEntropy35
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:17:51.168936+00:00
-- url     : https://prove2.me/theorems/e6aa5a23-15db-5c35-876d-f454cc5b99bb
-- title:
--   Sequential recovery at sparsely selected positions
-- statement:
--   The chain rule expresses the conditional entropy of a tuple as the sum of sequential logarithmic losses. Bounds on every adaptively selected subtuple control deviations of these losses from the available widths. Conditional sparsity then limits the cost of recovering erased symbols. An ordered class of pivots can be decoded from earlier differences and the observations outside that class.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ComparisonRead, Noncomputability.ComparisonLaw, Noncomputability.ObservedCost, Noncomputability.ClassOutside.

import Definitions.hex_b9.hex_1e.Def_NCEntropy34

/- Noncomputability.ComparisonRead -/
section
/-! # Quantum loss at the nominated comparisons -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ}

/-- Every ordinary arrow uses two erased symbols. The edge list and the
erased tuple suffice to compute its difference, even at trial points of
zero weight. -/
theorem differences_computed (valid : T.Valid q κ) (t : Noncomputability.Sampling.Nomination.Trial D n) :
    T.W t = diffs (T.arrows t.2) (T.V t).1 (T.V t).2 := by
  funext ⟨i,j⟩
  by_cases he : (i,j) ∈ T.arrows t.2
  · have ex : executes T.G t i j := valid.executed t (i,j) he
    have left : i ∈ erasedX T.G t := mem_filter.mpr ⟨mem_univ _, j, ex⟩
    have right : j ∈ erasedY T.G t := mem_filter.mpr ⟨mem_univ _, i, ex⟩
    simp [W, V, erasedPair, diffs, retain, left, right]
  · simp [W, diffs, he]

/-- The ordinary observation includes the flags in physical port order.
No matching of the underlying arrays is needed to compute differences. -/
theorem differences_fixed (valid : T.Valid q κ) (s t : Noncomputability.Sampling.Nomination.Trial D n)
    (obs : T.O s = T.O t) (pair : T.V s = T.V t) : T.W s = T.W t := by
  have flags : s.2 = t.2 := congrArg Prod.fst obs
  rw [T.differences_computed valid s, T.differences_computed valid t, flags, pair]

/-- Equation (B3) for a nomination test. The unmeasured reference is
arbitrary, provided a local channel realizes the prescribed joint law. -/
theorem quantum_comparison {D B : Type} [Fintype D] [Fintype B] [DecidableEq B]
    {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ} (valid : T.Valid q κ)
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))) :
    ρ.vonNeumann - ρ.marginalB.vonNeumann ≤
      given T.w T.V T.O - given T.w T.W T.O := by
  exact compare_read T.w (mass_nonneg T.base valid.pos valid.hp valid.hr)
    (nominal_one T.base valid.one T.p T.r valid.pp valid.rr)
    T.V T.W T.O (T.differences_fixed valid) ρ Φ joint

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.ComparisonLaw -/
section
/-! # Entropies of the physical comparison on a finite extension -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Nomination
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {Ω D : Type} [Fintype Ω] [Fintype D] [DecidableEq D] {b n Δ : ℕ}
    (T : Test D b n Δ) {q κ : ℝ} (valid : T.Valid q κ) (π : Rule b n)
    (f : Ω → Noncomputability.Sampling.Nomination.Trial D n) (side : Fin 6 → Bool) (l r tag : Ω → Ranks n 6)
    (u : Ω → ℝ) (ext : law u f = T.w)
include valid ext

/-- The two measured arrays have their original joint law, even when
the auxiliary labels depend on the arrays. -/
theorem lift_joint :
    let P := T.lift π f side l r tag
    law u (fun t => (P.X t,P.Y t)) = law T.base (fun d => (T.X d,T.Y d)) := by
  intro P
  have joint : law T.w (fun t => (T.X t.1,T.Y t.1)) = law T.base (fun d => (T.X d,T.Y d)) :=
    nominal_law T.base valid.one T.p T.r valid.pp valid.rr (fun d => (T.X d,T.Y d))
  rw [← ext, observe_twice] at joint
  exact joint

/-- The table independence assumptions bound both deficits. Auxiliary
labels do not enter the physical entropy of the differences. -/
theorem lift_law :
    let P := T.lift π f side l r tag
    ((n : ℝ)*b - given u P.X P.h ≤ T.defect) ∧
    ((n : ℝ)*b - given u P.Y P.h ≤ T.defect) ∧
    bits (law u P.flag) ≤ 2*(n : ℝ)*QIT.log2 ((Δ : ℝ)+3) ∧
    given u P.W P.Z = given T.w T.W T.O := by
  intro P
  let table (t : Noncomputability.Sampling.Nomination.Trial D n) := T.h t.1
  have hx : given T.w T.X₀ table = bits (law T.base T.X) :=
    nominal_given T.base valid.one T.p T.r valid.pp valid.rr T.X T.h valid.hx
  have hy : given T.w T.Y₀ table = bits (law T.base T.Y) :=
    nominal_given T.base valid.one T.p T.r valid.pp valid.rr T.Y T.h valid.hy
  have hf := flag_bits T.w (mass_nonneg T.base valid.pos valid.hp valid.hr)
    (nominal_one T.base valid.one T.p T.r valid.pp valid.rr) T.G valid.support
  rw [← ext, given_law] at hx hy
  rw [← ext, observe_twice] at hf
  change given u P.X P.h = _ at hx
  change given u P.Y P.h = _ at hy
  rw [hx, hy]
  refine ⟨le_max_left _ _, le_max_right _ _, hf, ?_⟩
  rw [← ext]
  exact (given_law u f T.W T.O).symm

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.ObservedCost -/
section
/-! # Conditional entropy of the reported bits on an adaptive set -/

namespace Noncomputability.Sampling
open Control Survival Sharing Finset Function

variable {b n : ℕ}

private def observedWidth (d : Draw b) : ℕ :=
  match d.1 with
  | none => 0
  | some true => b
  | some false => b/2

private theorem observed_word (d : Draw b) :
    ∃ (f : Word b → Word (observedWidth d))
      (g : Word (observedWidth d) → Word b × Word (b/2)),
      ∀ x, g (f x) = (if d.1 = some true then x else 0,
                     if d.1 = some false then d.2.map x else 0) := by
  rcases d with ⟨_|⟨_|_⟩,h⟩
  · exact ⟨fun _ => 0, fun _ => (0,0), fun _ => rfl⟩
  · exact ⟨h.map, fun y => (0,y), fun _ => rfl⟩
  · exact ⟨id, fun x => (x,0), fun _ => rfl⟩

private theorem observed_size (d : Fin n → Draw b) (A : Masks n) :
    QIT.log2 (Fintype.card (∀ i : ↥A, Word (observedWidth (d i.val)))) =
      A.card * (b : ℝ) - ∑ i ∈ A, (missing b (d i) : ℝ) := by
  have size : Fintype.card (∀ i : ↥A, Word (observedWidth (d i.val))) =
      2 ^ (∑ i ∈ A, observedWidth (d i)) := by
    rw [Fintype.card_pi, ← sum_coe_sort, ← prod_pow_eq_pow_sum]
    simp [Word, ZMod.card]
  have split (v : Draw b) : (observedWidth v : ℝ) = b - (missing b v : ℝ) := by
    rcases v with ⟨_|⟨_|_⟩,h⟩ <;>
      simp [observedWidth, missing, Nat.cast_sub (Nat.div_le_self b 2)]
  rw [size, Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', Nat.cast_sum]
  simp only [split, sum_sub_distrib, sum_const, nsmul_eq_mul]

/-- When the label fixes the public draws, the selected set, and the
unselected words, the message needs only the reported bits in the set. -/
theorem observed_cost {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (X : Ω → Rows b n) (d : Ω → Fin n → Draw b) (A : Ω → Masks n) (Z : Ω → W)
    (read : ∀ s t, Z s = Z t → d s = d t ∧ A s = A t ∧
      retain (X s) (A s)ᶜ = retain (X t) (A t)ᶜ) :
    given w (fun t => message (d t) (X t)) Z ≤
      (∑ t, w t * ((A t).card * (b : ℝ))) - missingCost w d A := by
  classical
  haveI : Nonempty Ω := by
    by_contra h
    letI := not_nonempty_iff.mp h
    simp at one
  let r := invFun Z
  have label (t) : Z (r (Z t)) = Z t := invFun_eq ⟨t, rfl⟩
  let D (y) := d (r y)
  let T (y) := A (r y)
  have draws (t) : D (Z t) = d t := (read _ _ (label t)).1
  have sets (t) : T (Z t) = A t := (read _ _ (label t)).2.1
  let C (y : W) := ∀ i : ↥(T y), Word (observedWidth (D y i.val))
  choose f g recover using fun v : Draw b => observed_word v
  let encode (t) : C (Z t) := fun i => f (D (Z t) i.val) (X t i.val)
  let decode (y : W) (c : C y) := fun i =>
    if hi : i ∈ T y then g (D y i) (c ⟨i,hi⟩) else message (D y) (X (r y)) i
  have ok (t) : decode (Z t) (encode t) = message (d t) (X t) := by
    funext i
    by_cases hi : i ∈ T (Z t)
    · simp only [decode, dif_pos hi, encode, recover, draws, message]
    · have same : X (r (Z t)) i = X t i := by
        have ht : i ∉ A t := (sets t) ▸ hi
        simpa only [retain, mem_compl, if_pos (show i ∉ A (r (Z t)) from hi), if_pos ht] using
          congrFun (read _ _ (label t)).2.2 i
      simp only [decode, dif_neg hi, draws, message, same]
  refine (given_alphabet w pos one _ Z C encode decode ok).trans_eq ?_
  rw [missingCost, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold C
  rw [observed_size, draws, sets, mul_sub]

end Noncomputability.Sampling
end

/- Noncomputability.ClassOutside -/
section
/-! # Entropy of the two outside arrays and the partner observations -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω D : Type} [Fintype Ω] [Fintype D] [DecidableEq D] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n)) (K : ℝ) (matchCost : Partners w X Y σ K)
    (A : Ω → Masks n) (d : Ω → Fin n → Draw b) (L : Ω → D)
    (labels : ∀ s t, L s = L t →
      A s = A t ∧ (A s).image (σ s) = (A t).image (σ t) ∧ d s = d t)

include pos one matchCost labels

/-- Charge the X complement directly and the Y complement by the reverse
predictor. The message then costs at most the visible width on the sample. -/
theorem class_outside :
    let B := fun t => (A t).image (σ t)
    let O := fun t => (retain (X t) (A t)ᶜ,retain (Y t) (B t)ᶜ)
    given w (fun t => (O t,message (d t) (Y t))) L ≤ (n : ℝ)*b + K - missingCost w d B := by
  intro B O
  let P := fun t => retain (X t) (A t)ᶜ
  let Q := fun t => retain (Y t) (B t)ᶜ
  have comp (t) : ((A t)ᶜ).image (σ t) = (B t)ᶜ := by
    ext i
    have h (S : Masks n) : i ∈ S.image (σ t) ↔ (σ t).symm i ∈ S := by
      rw [mem_image]
      constructor
      · rintro ⟨j,hj,rfl⟩
        simpa using hj
      · exact fun hj => ⟨_,hj,(σ t).apply_symm_apply i⟩
    rw [h, mem_compl, mem_compl, h]
  have pred := (matchCost (fun t => (A t)ᶜ)).2
  simp only [comp] at pred
  have partner : given w Q (fun t => (P t,L t)) ≤ K := by
    refine le_trans ?_ pred
    apply given_le w pos one
    · intro s t e
      obtain ⟨ep,el⟩ := Prod.mk.inj e
      obtain ⟨ea,eb,_⟩ := labels s t el
      exact Prod.ext ep (Prod.ext (congrArg (fun T : Masks n => Tᶜ) ea) (congrArg (fun T : Masks n => Tᶜ) eb))
    · exact fun _ _ _ e => e
  have raw := given_width w pos one X (fun t => (A t)ᶜ) L
    (fun s t e => congrArg (fun T : Masks n => Tᶜ) (labels s t e).1)
  have cost := observed_cost w pos one Y d B (fun t => (O t,L t)) (by
    intro s t e
    obtain ⟨eo,el⟩ := Prod.mk.inj e
    obtain ⟨_,eb,ed⟩ := labels s t el
    exact ⟨ed,eb,(Prod.mk.inj eo).2⟩)
  have size : (∑ t, w t * ((B t).card * (b : ℝ))) +
      (∑ t, w t * (((A t)ᶜ).card * (b : ℝ))) = (n : ℝ)*b := by
    have count (t) : (B t).card + ((A t)ᶜ).card = n := by
      unfold B
      rw [card_image_of_injective _ (σ t).injective, card_add_card_compl, Fintype.card_fin]
    rw [← sum_add_distrib]
    simp only [← mul_add, ← add_mul, ← Nat.cast_add, count, ← sum_mul, one, one_mul]
  have join : given w O L = given w P L + given w Q (fun t => (P t,L t)) :=
    given_chain w pos one P Q L
  change given w P L ≤ _ at raw
  rw [given_chain w pos one, join]
  linarith only [size, raw, partner, cost]

end Noncomputability.Sampling
end

/- Noncomputability.SequentialLoss -/
section
/-! # Chain rule for sequential log loss -/

namespace Noncomputability.Sampling
open Control Survival Finset

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (Z : Ω → Rows b n) (U : Ω → W)
include pos one

/-- The entropy of each prefix increases by the conditional entropy
of the next symbol given the preceding prefix. -/
theorem sequential_chain :
    given w Z U = ∑ i, given w (fun t => Z t i) (fun t => (U t, retain (Z t) (Iio i))) := by
  let info (S : Masks n) := bits (law w (fun t => (U t,retain (Z t) S)))
  let cost (i : Fin n) := given w (fun t => Z t i) (fun t => (U t,retain (Z t) (Iio i)))
  have step (i : Fin n) : info (insert i (Iio i)) = info (Iio i) + cost i := by
    unfold info cost given
    rw [add_sub_cancel]
    apply le_antisymm
    · apply determined_bits w pos one
      intro s t h
      obtain ⟨h₀,hi⟩ := Prod.mk.inj h
      refine Prod.ext (Prod.mk.inj h₀).1 ?_
      funext j
      by_cases e : j = i
      · subst j; simpa [retain] using hi
      · simpa only [retain,mem_insert,e,false_or] using congrFun (Prod.mk.inj h₀).2 j
    · apply determined_bits w pos one
      intro s t h
      obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
      exact Prod.ext (Prod.ext h₀ (retain_subset_eq _ _ _ _ _
        (subset_insert _ _) (subset_insert _ _) h₁)) (by simpa [retain] using congrFun h₁ i)
  let P (m : ℕ) := univ.filter fun i : Fin n => i.val < m
  have initial (m : ℕ) (hm : m ≤ n) :
      info (P m) = bits (law w U) + ∑ i ∈ P m, cost i := by
    induction m with
    | zero =>
      rw [show P 0 = ∅ by simp [P], sum_empty, add_zero]
      apply le_antisymm
      · exact determined_bits w pos one _ _ fun _ _ h => Prod.ext h (by funext i; simp [retain])
      · exact determined_bits w pos one _ _ fun _ _ h => (Prod.mk.inj h).1
    | succ m ih =>
      let i : Fin n := ⟨m,hm⟩
      have before : P m = Iio i := by ext j; simp [P,Fin.lt_def,i]
      have after : P (m+1) = insert i (Iio i) := by
        ext j
        simp only [P, mem_filter, mem_univ, true_and, mem_insert, mem_Iio, Fin.lt_def,
          Fin.ext_iff, i]
        omega
      have prev := ih (Nat.le_of_succ_le hm)
      rw [before] at prev
      rw [after, step, prev, sum_insert (by simp)]
      ring
  have result := initial n le_rfl
  have last : P n = univ := by ext j; simp [P]
  have full (t) : retain (Z t) univ = Z t := by funext i; simp [retain]
  rw [last] at result
  simp only [info,full] at result
  exact sub_eq_iff_eq_add'.mpr result

/-- The total expected log loss is the entropy of the full array
conditioned on the initial side information. -/
theorem sequential_loss :
    given w Z U = ∑ t, w t * ∑ i, seqLoss w Z U t i := by
  rw [sequential_chain w pos one Z U]
  simp only [given_point_loss w pos one, seqLoss, mul_sum]
  exact sum_comm

end Noncomputability.Sampling
end

/- Noncomputability.SequentialRead -/
section
/-! # Sequential prediction with a data-dependent set of missing words -/

namespace Noncomputability.Sampling
open Survival Finset

variable {Ω W D : Type} [Fintype Ω] [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
include pos one

/-- The decision to predict is known to the receiver. If no prediction
is required, the receiver already knows the symbol. -/
private theorem read_or_predict {A : Type} [Fintype A] [DecidableEq A]
    (X : Ω → A) (U : Ω → W) (V : Ω → D) (B : Ω → Prop) [DecidablePred B]
    (read : ∀ s t, V s = V t → U s = U t ∧ (B s ↔ B t) ∧ (¬ B s → X s = X t)) :
    given w X V ≤ ∑ t, w t * (if B t then pointLoss w X U t else 0) := by
  let side (t) : W × Option A := (U t, if B t then none else some (X t))
  let r (y : W × Option A) (x : A) := match y.2 with
    | none => conditionalMass w X U y.1 x
    | some a => if x = a then 1 else 0
  have less : given w X V ≤ given w X side := by
    apply given_le w pos one
    · intro s t h
      obtain ⟨hu,hb,hx⟩ := read s t h
      by_cases hs : B s
      · simp [side, hu, hs, hb.mp hs]
      · simp [side, hu, hs, mt hb.mpr hs, hx hs]
    · exact fun _ _ _ h => h
  have nn (y x) : 0 ≤ r y x := by
    rcases y with ⟨y,_|a⟩
    · exact conditional_nonneg w pos X U y x
    · exact ite_nonneg zero_le_one le_rfl
  have mass (y) : ∑ x, r y x ≤ 1 := by
    rcases y with ⟨y,_|a⟩
    · exact conditional_sum w pos X U y
    · simp [r]
  have good (t) (ht : 0 < w t) : 0 < r (side t) (X t) := by
    by_cases h : B t
    · simpa [r,side,h] using conditional_pos w pos X U t ht
    · simp [r,side,h]
  refine less.trans ((given_log_bound w pos one X side r nn mass good).trans_eq ?_)
  refine sum_congr rfl fun t _ => ?_
  by_cases h : B t <;> simp [r,side,h,pointLoss,QIT.log2_one]

/-- Predict the missing symbols in their original index order. The initial
side data supply the complement, and the preceding symbols are then known
at every step. No independence of the selected set is required. -/
theorem sequential_read {b n : ℕ} (Z : Ω → Rows b n) (U : Ω → W) (I : Ω → Masks n)
    (V : Ω → D) (read : ∀ s t, V s = V t →
      U s = U t ∧ I s = I t ∧ retain (Z s) (I s)ᶜ = retain (Z t) (I t)ᶜ) :
    given w (fun t => retain (Z t) (I t)) V ≤ ∑ t, w t * ∑ i ∈ I t, seqLoss w Z U t i := by
  have less : given w (fun t => retain (Z t) (I t)) V ≤ given w Z V := by
    refine given_le w pos one _ _ _ _ (fun _ _ h => h) ?_
    exact fun s t h e => congrArg₂ retain e (read s t h).2.1
  refine less.trans ?_
  rw [sequential_chain w pos one Z V]
  have each (i : Fin n) := read_or_predict w pos one (fun t => Z t i)
    (fun t => (U t,retain (Z t) (Iio i))) (fun t => (V t,retain (Z t) (Iio i)))
    (fun t => i ∈ I t) (by
      intro s t h
      obtain ⟨hv,prev⟩ := Prod.mk.inj h
      obtain ⟨hu,hs,seen⟩ := read s t hv
      refine ⟨Prod.ext hu prev, by simp only [hs], fun hi => ?_⟩
      simpa [retain, ← hs, hi] using congrFun seen i)
  refine (sum_le_sum fun i _ => each i).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rfl

end Noncomputability.Sampling
end

/- Noncomputability.ClassCompletion -/
section
/-! # Completing the matched class at the stated residual widths -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω : Type} [Fintype Ω] {b n : ℕ}

/-- Move the budget to physical positions on the partner side. -/
theorem class_budget (w : Ω → ℝ) (σ : Ω → Equiv.Perm (Fin n)) (J : Ω → Masks n)
    (d : Ω → Fin n → Draw b) (I : Ω → Masks n) :
    selectedMean w I (budgetAt σ J d) =
      missingCost w d (fun t => (I t ∩ J t).image (σ t)) := by
  refine sum_congr rfl fun t _ => congrArg (w t * ·) ?_
  simp only [budgetAt, ← sum_filter, filter_mem_eq_inter, sum_image (σ t).injective.injOn]

section
variable {H C W : Type} 
    [Fintype W] [DecidableEq W] (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)
    (one : ∑ t, w t = 1) (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n))
    (K : ℝ) (matchCost : Partners w X Y σ K) (h : Ω → H) (c : Ω → C)
    (J : Ω → Masks n) (d : Ω → Fin n → Draw b) (U : Ω → W)
    (info : ClassRead X Y σ h c J d U)

include pos one matchCost info

/-- The upper bound in (B4). The conditioning variable supplies the two sets.
No enumeration of the matched pairs is charged or revealed. -/
theorem class_completion :
    given w (classRow X J) U ≤ (∑ t, w t * ∑ i, budgetAt σ J d t i) + K := by
  let L := fun t => (J t).image (σ t)
  let V := classRow Y L
  have read : ReadsDraw Y d U := by
    intro s t e
    obtain ⟨eh,ec,em⟩ := info.read s t e
    exact ⟨(info.labels s t eh ec).2.2,em⟩
  have sets (s t) (e : U s = U t) : J s = J t ∧ L s = L t := by
    obtain ⟨eh,ec,_⟩ := info.read s t e
    exact ⟨(info.labels s t eh ec).1,(info.labels s t eh ec).2.1⟩
  have cost := missing_cost w pos one Y d U read L (fun s t e => (sets s t e).2)
  have budget := class_budget w σ J d (fun _ => univ)
  simp only [selectedMean,univ_inter] at budget
  have pred : given w (classRow X J) (fun t => (V t,U t)) ≤ K := by
    refine le_trans ?_ (matchCost J).1
    apply given_le w pos one
    · intro s t e
      obtain ⟨ev,eu⟩ := Prod.mk.inj e
      exact Prod.ext ev (Prod.ext (sets s t eu).1 (sets s t eu).2)
    · exact fun _ _ _ e => e
  change given w V U ≤ missingCost w d L at cost
  rw [budget]
  refine le_trans ?_ (add_le_add cost pred)
  rw [← given_chain w pos one]
  exact given_le w pos one _ _ _ _ (fun _ _ e => e) (fun _ _ _ e => (Prod.mk.inj e).2)

end

end Noncomputability.Sampling
end

/- Noncomputability.ClassDeficit -/
section
/-! # A converse for an arbitrary data-dependent set of positions -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω H C W : Type} [Fintype Ω] [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {b n : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)
    (one : ∑ t, w t = 1) (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n))
    (K : ℝ) (matchCost : Partners w X Y σ K) (h : Ω → H) (c : Ω → C)
    (J : Ω → Masks n) (d : Ω → Fin n → Draw b) (U : Ω → W)
    (info : ClassRead X Y σ h c J d U)

include pos one matchCost info

/-- Inequality (B5), including sets chosen from the realized log losses.
The tables can be correlated with the arrays if we pay the corresponding
conditional deficit. The set I may include padded coordinates. -/
theorem class_deficit (I : Ω → Masks n) :
    selectedMean w I (budgetAt σ J d) -
      ((n : ℝ)*b - given w X h + bits (law w c) + 2*n + K) ≤
    selectedMean w I (seqLoss w (classRow X J) U) := by
  let A := fun t => I t ∩ J t
  let B := fun t => (A t).image (σ t)
  let L := fun t => (h t,c t,I t,B t)
  let Z := classRow X J
  let T := fun t => retain (Z t) (I t)
  let O := fun t => (retain (X t) (A t)ᶜ,retain (Y t) (B t)ᶜ)
  let Q := fun t => (O t,message (d t) (Y t))
  let V := fun t => (Q t,L t)
  have spec (s t) (e : L s = L t) :
      h s = h t ∧ c s = c t ∧ I s = I t ∧ B s = B t := by
    simpa only [L, Prod.mk.injEq] using e
  have labels (s t) (e : L s = L t) :
      A s = A t ∧ B s = B t ∧ d s = d t := by
    obtain ⟨eh,ec,ei,eb⟩ := spec s t e
    obtain ⟨ej,_,ed⟩ := info.labels s t eh ec
    exact ⟨congrArg₂ (· ∩ ·) ei ej,eb,ed⟩
  have cost : given w Q L ≤ (n : ℝ)*b + K - missingCost w d B :=
    class_outside w pos one X Y σ K matchCost A d L labels
  have outside (s t) (e : V s = V t) :
      U s = U t ∧ I s = I t ∧ retain (Z s) (I s)ᶜ = retain (Z t) (I t)ᶜ := by
    obtain ⟨eq,el⟩ := Prod.mk.inj e
    obtain ⟨eh,ec,ei,_⟩ := spec s t el
    obtain ⟨eo,em⟩ := Prod.mk.inj eq
    obtain ⟨ex,ey⟩ := Prod.mk.inj eo
    obtain ⟨ej,ej',_⟩ := info.labels s t eh ec
    have sx (v) : (J v)ᶜ ⊆ (A v)ᶜ := by
      intro i hi
      exact mem_compl.mpr fun ha => mem_compl.mp hi (mem_inter.mp ha).2
    have sy (v) : ((J v).image (σ v))ᶜ ⊆ (B v)ᶜ := by
      intro i hi
      apply mem_compl.mpr
      rintro ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact mem_compl.mp hi (mem_image_of_mem _ (mem_inter.mp hj).2)
    refine ⟨info.outside s t eh ec ?_ ?_ em,ei,?_⟩
    · rw [ej]
      exact retain_subset_eq _ _ _ _ _ (ej ▸ sx s) (sx t) ex
    · rw [ej']
      exact retain_subset_eq _ _ _ _ _ (ej' ▸ sy s) (sy t) ey
    · funext i
      by_cases hi : i ∈ I t
      · simp [ei,retain,hi]
      have hi' : i ∉ I s := ei.symm ▸ hi
      have eqx : X s i = X t i := by simpa [retain,A,hi,hi'] using congrFun ex i
      simp [Z,classRow,retain,ei,hi,ej,eqx]
  have pred : given w T V ≤ selectedMean w I (seqLoss w Z U) :=
    sequential_read w pos one Z U I V outside
  have decode : given w X L ≤ given w (fun t => (Q t,T t)) L := by
    apply given_le w pos one _ _ _ _ (fun _ _ e => e)
    intro s t _ e
    obtain ⟨eq,et⟩ := Prod.mk.inj e
    have ex := (Prod.mk.inj (Prod.mk.inj eq).1).1
    have selected (u) : T u = retain (X u) (A u) := by
      funext i
      by_cases hi : i ∈ I u <;> simp [T,Z,classRow,retain,A,hi]
    rw [selected,selected] at et
    have full := retain_union_eq _ _ _ _ _ _ et ex
    have un (x : Rows b n) : retain x univ = x := by funext i; simp [retain]
    rwa [union_compl,union_compl,un,un] at full
  rw [given_chain w pos one] at decode
  have coded := decode.trans (add_le_add cost pred)
  let record := fun t => (c t,I t,B t)
  have overhead : bits (law w record) ≤ bits (law w c) + 2*n := by
    refine (observed_pair w pos one c (fun t => (I t,B t))).trans (add_le_add le_rfl ?_)
    rw [two_mul]
    exact (observed_pair w pos one I B).trans (add_le_add (mask_bits w pos one I) (mask_bits w pos one B))
  have start : given w X h ≤ given w X L + (bits (law w c) + 2*n) :=
    (forget_aux w pos one X h record).trans (add_le_add le_rfl overhead)
  rw [class_budget]
  change missingCost w d B - _ ≤ selectedMean w I (seqLoss w Z U)
  linarith only [coded, start]

end Noncomputability.Sampling
end

/- Noncomputability.DeviationSum -/
section
/-! # Absolute deviations from a budget using every adaptive subset -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω : Type} [Fintype Ω] {n : ℕ} (w : Ω → ℝ)

/-- Choose the positions with negative deviation on the realized sample.
In particular this choice need not be fixed before observing the symbols. -/
theorem deviation_sum (L r : Ω → Fin n → ℝ) (a e : ℝ)
    (total : (∑ t, w t * ∑ i, L t i) ≤ (∑ t, w t * ∑ i, r t i) + a)
    (each : ∀ I : Ω → Masks n, selectedMean w I r - e ≤ selectedMean w I L) :
    (∑ t, w t * ∑ i, |L t i - r t i|) ≤ a + 2*e := by
  let A := fun t => univ.filter (fun i => L t i < r t i)
  have point (x y : ℝ) : |x-y| = x-y + 2*((if x < y then y else 0) -
      (if x < y then x else 0)) := by
    by_cases h : x < y
    · rw [if_pos h,if_pos h,abs_of_neg (sub_neg.mpr h)]
      ring
    · rw [if_neg h,if_neg h,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
      ring
  have eq : (∑ t, w t * ∑ i, |L t i - r t i|) =
      (∑ t, w t * ∑ i, L t i) - (∑ t, w t * ∑ i, r t i) +
      2*(selectedMean w A r - selectedMean w A L) := by
    simp only [selectedMean,A,sum_filter,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
    rw [point]; ring
  linarith only [eq,total,each A]

/-- The same estimate controls either sign of the mean error. -/
theorem selected_deviation (pos : ∀ t, 0 ≤ w t) (I : Ω → Masks n) (L r : Ω → Fin n → ℝ) :
    |selectedMean w I L - selectedMean w I r| ≤ selectedMean w I (fun t i => |L t i - r t i|) := by
  unfold selectedMean
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (pos t),← sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pos t)

end Noncomputability.Sampling
end

/- Noncomputability.RareWeight -/
section
/-! # Selection of deviations determined by the conditioning record -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical

/-- A function constant on each record class can be taken outside
the sum over that class, including when the class is empty. -/
private theorem sum_by_record {Ω D : Type} [Fintype D] (w : Ω → ℝ) (R : Ω → D)
    (g : D → ℝ) (S : Finset Ω) :
    (∑ t ∈ S, w t * g (R t)) =
      ∑ d, (∑ t ∈ S.filter (fun t => R t = d), w t) * g d := by
  rw [← sum_fiberwise S R]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

/-- The selection estimate in (B6). The deviation may depend arbitrarily
on the record. The selected positions need not be independent. -/
theorem rare_weight {Ω D : Type} [Fintype Ω] [Fintype D] {n : ℕ}
    (w : Ω → ℝ) (R : Ω → D) (I : Ω → Masks n) (δ : ℝ) (rare : Rare w R I δ)
    (f : Ω → Fin n → ℝ) (nn : ∀ t i, 0 ≤ f t i)
    (same : ∀ s t, R s = R t → f s = f t) :
    (∑ t, w t * ∑ i ∈ I t, f t i) ≤ δ * ∑ t, w t * ∑ i, f t i := by
  let g (d : D) := if h : ∃ t, R t = d then f h.choose else 0
  have nonneg (d i) : 0 ≤ g d i := by
    unfold g
    split
    · exact nn _ _
    · exact le_rfl
  have eg (t) : f t = g (R t) := by
    have h : ∃ s, R s = R t := ⟨t,rfl⟩
    unfold g
    rw [dif_pos h]
    exact same _ _ h.choose_spec.symm
  have expand (t) : (∑ i ∈ I t, f t i) = ∑ i, if i ∈ I t then f t i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [expand, eg, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, ← mul_sum, sum_by_record w R (fun d => g d i),
    sum_by_record w R (fun d => g d i), mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [filter_filter, ← mul_assoc]
  simpa only [and_comm] using mul_le_mul_of_nonneg_right (rare i d) (nonneg d i)

end Noncomputability.Sampling
end

/- Noncomputability.ClassDeviation -/
section
/-! # Selecting the deviations on a sparse set of ports -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω H C W : Type} [Fintype Ω] [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {b n : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)
    (one : ∑ t, w t = 1) (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n))
    (K : ℝ) (matchCost : Partners w X Y σ K) (h : Ω → H) (c : Ω → C)
    (J : Ω → Masks n) (d : Ω → Fin n → Draw b) (U : Ω → W)
    (info : ClassRead X Y σ h c J d U)

include pos one matchCost info

/-- The expected sum of absolute deviations on the whole class is
controlled by the deficit, matching cost and label entropy. -/
theorem class_deviation :
    (∑ t, w t * ∑ i, |seqLoss w (classRow X J) U t i - budgetAt σ J d t i|) ≤
      deviationCost w X K h c := by
  apply deviation_sum w _ _ K _ _ (class_deficit w pos one X Y σ K matchCost h c J d U info)
  rw [← sequential_loss w pos one]
  exact class_completion w pos one X Y σ K matchCost h c J d U info

/-- The conditioning record is used only for the probability estimate.
The decoder is not supplied with the arrays or permutation. -/
theorem class_rare (I : Ω → Masks n) (δ : ℝ) (hδ : 0 ≤ δ)
    (rare : Rare w (fun t => (X t,Y t,σ t,h t,c t)) I δ) :
    selectedMean w I (fun t i => |seqLoss w (classRow X J) U t i - budgetAt σ J d t i|) ≤
      δ * deviationCost w X K h c := by
  let f := fun t i => |seqLoss w (classRow X J) U t i - budgetAt σ J d t i|
  have same (s t) (e : (X s,Y s,σ s,h s,c s) = (X t,Y t,σ t,h t,c t)) : f s = f t := by
    simp only [Prod.mk.injEq] at e
    obtain ⟨ex,ey,es,eh,ec⟩ := e
    obtain ⟨ej,el,ed⟩ := info.labels s t eh ec
    have eu : U s = U t := info.outside s t eh ec
      (by rw [ex,ej]) (by rw [ey,el]) (by rw [ed,ey])
    have ez : classRow X J s = classRow X J t := congrArg₂ retain ex ej
    funext i
    simp only [f,seqLoss,pointLoss,ez,eu,budgetAt,es,ed,ej]
  exact (rare_weight w _ I δ rare f (fun _ _ => abs_nonneg _) same).trans
    (mul_le_mul_of_nonneg_left
      (class_deviation w pos one X Y σ K matchCost h c J d U info) hδ)

end Noncomputability.Sampling
end

/- Noncomputability.SequentialSandwich -/
section
/-! # Selected sequential loss between two conditional entropies -/

namespace Noncomputability.Sampling
open Control Survival Finset

/-- In (B7) the auxiliary label identifies the selection together with U.
Only the upper bound pays for this label, once for the entire class. -/
theorem sequential_sandwich {Ω W G : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    [Fintype G] [DecidableEq G] {b n : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)
    (one : ∑ t, w t = 1) (X : Ω → Rows b n) (J : Ω → Masks n) (U : Ω → W)
    (g : Ω → G) (I : Ω → Masks n) (inside : ∀ t, I t ⊆ J t)
    (mark : ∀ s t, U s = U t → g s = g t → I s = I t) :
    let Z := classRow X J
    let A := fun t => retain (X t) (I t)
    let B := fun t => retain (X t) (J t \ I t)
    given w A (fun t => (B t,U t,g t)) ≤ selectedMean w I (seqLoss w Z U) ∧
    selectedMean w I (seqLoss w Z U) ≤ given w A (fun t => (U t,g t)) + bits (law w g) := by
  intro Z A B
  have left (t) : retain (Z t) (I t) = A t := by
    funext i
    by_cases hi : i ∈ I t
    · simp [Z, classRow, A, retain, hi, inside t hi]
    · simp [A, retain, hi]
  have right (t) : retain (Z t) (I t)ᶜ = B t := by
    funext i
    by_cases hi : i ∈ I t <;> simp [Z, classRow, B, retain, hi]
  constructor
  · have main := sequential_read w pos one Z U I (fun t => (B t,U t,g t)) (by
      intro s t h
      obtain ⟨hb,hug⟩ := Prod.mk.inj h
      obtain ⟨hu,hg⟩ := Prod.mk.inj hug
      exact ⟨hu, mark s t hu hg, (right s).trans (hb.trans (right t).symm)⟩)
    simpa only [left, selectedMean] using main
  let V (t) := (U t,g t)
  have rest : given w B (fun t => (A t,V t)) ≤ selectedMean w (fun t => (I t)ᶜ) (seqLoss w Z U) := by
    have other := sequential_read w pos one Z U (fun t => (I t)ᶜ) (fun t => (A t,V t)) (by
      intro s t h
      obtain ⟨ha,hv⟩ := Prod.mk.inj h
      obtain ⟨hu,hg⟩ := Prod.mk.inj hv
      refine ⟨hu, congrArg (fun x : Masks n => xᶜ) (mark s t hu hg), ?_⟩
      simpa only [compl_compl,left] using ha)
    simpa only [right, selectedMean] using other
  have joint : given w Z V ≤ given w A V + given w B (fun t => (A t,V t)) := by
    rw [← given_chain w pos one A B V]
    refine given_le w pos one _ _ _ _ (fun _ _ h => h) ?_
    intro s t _ h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    rw [← left, ← left] at ha
    rw [← right, ← right] at hb
    have union := retain_union_eq _ _ _ _ _ _ ha hb
    funext i
    simpa [retain,union_compl] using congrFun union i
  have split : selectedMean w I (seqLoss w Z U) + selectedMean w (fun t => (I t)ᶜ) (seqLoss w Z U) =
      given w Z U := by
    rw [sequential_loss w pos one, selectedMean, selectedMean, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [← mul_add, sum_add_sum_compl]
  have drop : given w Z U ≤ given w Z V + bits (law w g) := forget_aux w pos one Z U g
  change selectedMean w I (seqLoss w Z U) ≤ given w A V + bits (law w g)
  linarith only [rest, joint, split, drop]

end Noncomputability.Sampling
end

/- Noncomputability.ClassSelection -/
section
/-! # The selection estimate of Appendix B -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω H C W : Type} [Fintype Ω] [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C]
    [Fintype W] [DecidableEq W] {b n : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)
    (one : ∑ t, w t = 1) (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n))
    (K : ℝ) (matchCost : Partners w X Y σ K) (h : Ω → H) (c : Ω → C)
    (J : Ω → Masks n) (d : Ω → Fin n → Draw b) (U : Ω → W)
    (info : ClassRead X Y σ h c J d U)

include pos one matchCost info

/-- A single matched class, allowing the selection to depend on the data.
The first conclusion gives (B6). The second bounds recovery when all other
symbols in the class are known. The third bounds the entropy supplied by
pivots without supplying the other symbols in their class. -/
theorem class_selection {G : Type} [Fintype G] [DecidableEq G] (g : Ω → G)
    (I : Ω → Masks n) (inside : ∀ t, I t ⊆ J t)
    (mark : ∀ s t, U s = U t → g s = g t → I s = I t)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (rare : Rare w (fun t => (X t,Y t,σ t,h t,c t)) I δ) :
    let Z := classRow X J
    let A := fun t => retain (X t) (I t)
    let B := fun t => retain (X t) (J t \ I t)
    let r := budgetAt σ J d
    let E := δ * deviationCost w X K h c
    selectedMean w I (fun t i => |seqLoss w Z U t i - r t i|) ≤ E ∧
    given w A (fun t => (B t,U t,g t)) ≤ selectedMean w I r + E ∧
    selectedMean w I r - E - bits (law w g) ≤ given w A (fun t => (U t,g t)) := by
  intro Z A B r E
  have dev := class_rare w pos one X Y σ K matchCost h c J d U info I δ hδ rare
  have pm := abs_le.mp ((selected_deviation w pos I (seqLoss w Z U) r).trans dev)
  obtain ⟨left,right⟩ := sequential_sandwich w pos one X J U g I inside mark
  refine ⟨dev,left.trans ?_,?_⟩
  · exact (sub_le_iff_le_add'.mp pm.2)
  · apply sub_le_iff_le_add.mpr
    exact le_trans (by linarith only [pm.1]) right

end Noncomputability.Sampling
end

/- Noncomputability.RareRelabel -/
section
/-! # Conditional sparsity after coarsening the record -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- One may forget part of the record without changing the sparsity rate.
The proof uses no positivity condition on the masses of individual fibers. -/
theorem rare_relabel {Ω D E : Type} [Fintype Ω] [Fintype D] {n : ℕ}
    (w : Ω → ℝ) (R : Ω → D) (I : Ω → Masks n) (δ : ℝ) (rare : Rare w R I δ)
    (S : Ω → E) (read : ∀ s t, R s = R t → S s = S t) : Rare w S I δ := by
  intro i d
  let f (t : Ω) (j : Fin n) : ℝ := if j = i then (if S t = d then 1 else 0) else 0
  have nn (t j) : 0 ≤ f t j := ite_nonneg (ite_nonneg zero_le_one le_rfl) le_rfl
  have same (s t) (e : R s = R t) : f s = f t := by funext j; simp only [f, read s t e]
  have bound := rare_weight w R I δ rare f nn same
  simp only [f, sum_ite_eq',mem_univ, if_true,mul_ite,mul_one,mul_zero] at bound
  simpa only [sum_filter, ← ite_and, and_comm] using bound

end Noncomputability.Sampling
end

/- Noncomputability.RecoveryStage -/
section
/-! # Recovering the erased words from one side of the comparison -/

namespace Noncomputability.Sampling.Nomination
open Control Survival Switching Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- One application of the matched-class estimate. The record used for the
probability bound may include all array data. The actual receiver V sees
only the surviving reports, index information and the tables. -/
theorem recovery_stage {Ω W H R : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype R] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n)) (K : ℝ) (cost : Partners w X Y σ K)
    (h : Ω → H) (table : H → Fin n → Hash b)
    (a c : Ω → Widths n) (I : Ω → Masks n) (inside : ∀ t, I t ⊆ whole (a t))
    (S : Ω → R) (δ : ℝ) (hδ : 0 ≤ δ) (rare : Rare w S I δ)
    (record : ∀ s t, S s = S t → X s = X t ∧ Y s = Y t ∧ σ s = σ t ∧
      h s = h t ∧ a s = a t ∧ c s = c t)
    (V : Ω → W) (read : ∀ s t, V s = V t → I s = I t ∧ h s = h t ∧
      retain (X s) (whole (a s) \ I s) = retain (X t) (whole (a t) \ I t) ∧
      message (draws (c s) (table (h s))) (Y s) = message (draws (c t) (table (h t))) (Y t)) :
    given w (fun t => retain (X t) (I t)) V ≤
      (∑ t, w t * stageBits b (σ t) (a t) (c t) (I t) (table (h t))) + 4*n +
      δ * (3*K + 2*((n : ℝ)*b - given w X h + 6*n)) := by
  let J := fun t => whole (a t)
  let L := fun t => (J t).image (σ t)
  let C := fun t => (J t,L t,c t)
  let d := fun t => draws (c t) (table (h t))
  let U := fun t => (h t,C t,message (d t) (Y t))
  have info : ClassRead X Y σ h C J d U := by
    constructor
    · intro s t eh ec
      obtain ⟨ej,el,ew⟩ : J s = J t ∧ L s = L t ∧ c s = c t := by
        simpa only [C, Prod.mk.injEq] using ec
      exact ⟨ej,el,by unfold d; rw [ew,eh]⟩
    · intro s t e
      simpa only [U,Prod.mk.injEq] using e
    · intro s t eh ec _ _ em
      exact Prod.ext eh (Prod.ext ec em)
  have sparse : Rare w (fun t => (X t,Y t,σ t,h t,C t)) I δ := by
    apply rare_relabel w S I δ rare
    intro s t e
    obtain ⟨ex,ey,es,eh,ea,ec⟩ := record s t e
    simp only [C,L,J,ex,ey,es,eh,ea,ec]
  have bd := (class_selection w pos one X Y σ K cost h C J d U info I I inside
    (fun _ _ _ e => e) δ hδ sparse).2.1
  have aux : bits (law w C) ≤ 4*n := by
    have pair := (observed_pair w pos one L c).trans
      (add_le_add (mask_bits w pos one L) (width_bits w pos one c))
    refine (observed_pair w pos one J (fun t => (L t,c t))).trans ?_
    exact (add_le_add (mask_bits w pos one J) pair).trans_eq (by ring)
  let T := fun t => retain (X t) (I t)
  have applyBound : given w T (fun t => (V t,C t)) ≤
      selectedMean w I (budgetAt σ J d) + δ * deviationCost w X K h C := by
    refine le_trans ?_ bd
    apply given_le w pos one
    · intro s t e
      obtain ⟨ev,ec⟩ := Prod.mk.inj e
      obtain ⟨ei,eh,eb,em⟩ := read s t ev
      exact Prod.ext eb (Prod.ext (Prod.ext eh (Prod.ext ec em)) ei)
    · exact fun _ _ _ e => e
  have err : deviationCost w X K h C ≤ 3*K + 2*((n : ℝ)*b - given w X h + 6*n) := by
    unfold deviationCost
    linarith only [aux]
  refine (forget_aux w pos one T V C).trans ((add_le_add applyBound aux).trans ?_)
  rw [add_right_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left err hδ)

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.RareChange -/
section
/-! # Conditional probabilities by changing the public choices -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical

variable {Ω D : Type} [Fintype Ω] {n : ℕ}
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)

include pos

omit [Fintype Ω] in
/-- Sum over the preimages of each target before summing over targets. -/
private theorem change_sum (S T : Finset Ω) (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (F : Ω → Ω)
    (maps : ∀ t ∈ S, F t ∈ T) (ratio : ∀ t ∈ S, w t ≤ a * w (F t))
    (count : ∀ u, (S.filter (fun t => F t = u)).card ≤ m) :
    (∑ t ∈ S, w t) ≤ (m : ℝ)*a * ∑ u ∈ T, w u := by
  rw [← sum_fiberwise_of_maps_to maps w, mul_sum]
  refine sum_le_sum fun u _ => ?_
  refine (sum_le_card_nsmul _ _ (a * w u) ?_).trans ?_
  · intro t ht
    obtain ⟨hs,rfl⟩ := mem_filter.mp ht
    exact ratio t hs
  · rw [nsmul_eq_mul, mul_assoc (m : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count u)) (mul_nonneg ha (pos u))

variable (R : Ω → D) (I : Ω → Masks n)

/-- Changing a selected outcome while preserving its record costs at
most the weight ratio times the maximum number of preimages. -/
theorem rare_change (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (F : Fin n → Ω → Ω)
    (preserve : ∀ i t, i ∈ I t → R (F i t) = R t)
    (ratio : ∀ i t, i ∈ I t → w t ≤ a * w (F i t))
    (count : ∀ i u, (univ.filter (fun t => i ∈ I t ∧ F i t = u)).card ≤ m) :
    Rare w R I ((m : ℝ)*a) := by
  intro i d
  refine change_sum w pos _ _ a ha m (F i) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hd,hi⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, (preserve i t hi).trans hd⟩
  · exact fun t ht => ratio i t (mem_filter.mp ht).2.2
  · intro u
    refine le_trans (card_le_card ?_) (count i u)
    intro t ht
    obtain ⟨hs,hf⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2, hf⟩

/-- Different classes of selected outcomes may have different ratios
and multiplicity bounds. The change need not preserve the class. -/
theorem rare_change_sum {J : Type} [Fintype J] [DecidableEq J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (m : J → ℕ) (F : Fin n → Ω → Ω) (cls : Fin n → Ω → J)
    (preserve : ∀ i t, i ∈ I t → R (F i t) = R t)
    (ratio : ∀ i t, i ∈ I t → w t ≤ a (cls i t) * w (F i t))
    (count : ∀ i j u,
      (univ.filter (fun t => i ∈ I t ∧ cls i t = j ∧ F i t = u)).card ≤ m j) :
    Rare w R I (∑ j, (m j : ℝ)*a j) := by
  intro i d
  rw [← sum_fiberwise _ (cls i) w, sum_mul]
  refine sum_le_sum fun j _ => change_sum w pos _ _ _ (ha j) _ (F i) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hd,hi⟩ := (mem_filter.mp (mem_filter.mp ht).1).2
    exact mem_filter.mpr ⟨mem_univ _, (preserve i t hi).trans hd⟩
  · intro t ht
    obtain ⟨hs,hj⟩ := mem_filter.mp ht
    rw [← hj]
    exact ratio i t (mem_filter.mp hs).2.2
  · intro u
    refine le_trans (card_le_card ?_) (count i j u)
    intro t ht
    obtain ⟨hs,hf⟩ := mem_filter.mp ht
    obtain ⟨he,hj⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.2, hj, hf⟩

/-- The three lengths in (B8). Here ε is z / κ², Δ is the degree
bound, and the component containing the pivot has length len i t + 1.
The hypotheses describe cancellation of that component at fixed record. -/
theorem rare_pivot (ε : ℝ) (hε : 0 ≤ ε) (h1 : ε ≤ 1) (Δ : ℕ)
    (F : Fin n → Ω → Ω) (len : Fin n → Ω → Fin 3)
    (preserve : ∀ i t, i ∈ I t → R (F i t) = R t)
    (ratio : ∀ i t, i ∈ I t → w t ≤ 7^4 * ε^((len i t).val+1) * w (F i t))
    (count : ∀ i j u, (univ.filter (fun t => i ∈ I t ∧ len i t = j ∧ F i t = u)).card ≤
      (j.val + 3) * Δ^(j.val + 1)) :
    Rare w R I (7^4 * (3*(Δ:ℝ) + 4*(Δ:ℝ)^2 + 5*(Δ:ℝ)^3) * ε) := by
  have bound (i t) (hi : i ∈ I t) : w t ≤ 7^4 * ε * w (F i t) := by
    refine (ratio i t hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (pos _))
    rw [pow_succ]
    exact mul_le_of_le_one_left hε (pow_le_one₀ hε h1)
  have total := rare_change_sum w pos R I (fun _ : Fin 3 => 7^4 * ε) (fun _ => by positivity)
    (fun j => (j.val + 3) * Δ^(j.val + 1)) F len preserve bound count
  have coeff : (∑ j : Fin 3, (((j.val + 3) * Δ^(j.val + 1) : ℕ) : ℝ) * (7^4 * ε)) =
      7^4 * (3*(Δ:ℝ) + 4*(Δ:ℝ)^2 + 5*(Δ:ℝ)^3) * ε := by
    norm_num [Fin.sum_univ_succ]
    ring
  rw [← coeff]
  exact total

end Noncomputability.Sampling
end

/- Noncomputability.NominationRare -/
section
/-! # Conditional sparsity of erased symbols in Appendix B -/

namespace Noncomputability.Sampling.Nomination
open Finset
open scoped Classical

variable {D : Type} {n Δ : ℕ}

/-- For a selected port the nominated physical counterpart is unique.
The default at an abstention will never be used in the count. -/
private def peer (i : Fin n) : Port n → Fin n := Sum.elim (fun _ => i) id

private theorem hit_X (G : Graph n Δ) (i : Fin n) (t : Noncomputability.Sampling.Nomination.Trial D n) (hi : i ∈ erasedX G t) :
    executes G t i (peer i (t.2.1 i)) := by
  obtain ⟨j,h⟩ := (mem_filter.mp hi).2
  rw [h.2.2.1]
  exact h

private theorem hit_Y (G : Graph n Δ) (j : Fin n) (t : Noncomputability.Sampling.Nomination.Trial D n) (hj : j ∈ erasedY G t) :
    executes G t (peer j (t.2.2 j)) j := by
  obtain ⟨i,h⟩ := (mem_filter.mp hj).2
  rw [h.2.2.2]
  exact h

private theorem preimage_mem {Ω : Type} [Fintype Ω] {I : Ω → Masks n} {F : Fin n → Ω → Ω}
    {i : Fin n} {t u : Ω}
    (h : t ∈ univ.filter (fun s => i ∈ I s ∧ F i s = u)) : i ∈ I t ∧ F i t = u :=
  (mem_filter.mp h).2

variable [Fintype D] {q κ : ℝ} (G : Graph n Δ) (base : D → ℝ) (hb : ∀ d, 0 ≤ base d)
    (p r : Fin n → Port n → ℝ) (hp : Bounds p q κ) (hr : Bounds r q κ) (hκ : 0 < κ)
include hb hp hr hκ

/-- First recovery. Set the second width to zero. For each changed
trial, restoring a pair with one of the first port's neighbors lists
all possible original trials. -/
theorem rare_X :
    Rare (mass base p r) (recordX G) (erasedX G) ((Δ:ℝ) * (2*q^2/κ^2)) := by
  let F (i : Fin n) (t : Noncomputability.Sampling.Nomination.Trial D n) := cancel t i (peer i (t.2.1 i)) none
  refine rare_change _ (mass_nonneg base hb hp hr) _ _ _ (by positivity) Δ F
    (fun i t hi => cancel_X (hit_X G i t hi))
    (fun i t hi => weight_X base hb hp hr hκ (hit_X G i t hi)) ?_
  intro i u
  refine le_trans (card_le_card ?_) ((card_image_le (f := restore u i)).trans (G.first_degree i))
  intro t ht
  obtain ⟨hi,eq⟩ := preimage_mem ht
  have hit := hit_X G i t hi
  refine mem_image.mpr ⟨_,hit.1,?_⟩
  rw [← eq]
  exact restore_cancel hit none

/-- Second recovery. Both ports keep their full width, so the original
width lists are preserved. At most Δ choices of the first endpoint
could have produced any one changed trial. -/
theorem rare_Y :
    Rare (mass base p r) recordY (erasedY G) ((Δ:ℝ) * (4*q^2/κ^2)) := by
  let F (j : Fin n) (t : Noncomputability.Sampling.Nomination.Trial D n) := cancel t (peer j (t.2.2 j)) j (some true)
  refine rare_change _ (mass_nonneg base hb hp hr) _ _ _ (by positivity) Δ F
    (fun j t hj => cancel_Y (hit_Y G j t hj))
    (fun j t hj => weight_Y base hb hp hr hκ (hit_Y G j t hj)) ?_
  intro j u
  refine le_trans (card_le_card ?_)
    ((card_image_le (f := fun i => restore u i j)).trans (G.second_degree j))
  intro t ht
  obtain ⟨hj,eq⟩ := preimage_mem ht
  have hit := hit_Y G j t hj
  refine mem_image.mpr ⟨_,hit.2.1,?_⟩
  rw [← eq]
  exact restore_cancel hit (some true)

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.TouchedStages -/
section
/-! # Counting the width saved at each touched vertex -/

namespace Noncomputability.Sampling.Nomination
open Switching Finset
open scoped Classical

variable {D : Type} {b n Δ : ℕ}

theorem erasedX_whole (G : Graph n Δ) (t : Noncomputability.Sampling.Nomination.Trial D n) :
    erasedX G t ⊆ whole (firstW t) := by
  intro i hi
  obtain ⟨j,h⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, by simp [firstW, h.2.2.1, width]⟩

theorem erasedY_whole (G : Graph n Δ) (t : Noncomputability.Sampling.Nomination.Trial D n) :
    erasedY G t ⊆ whole (secondW t) := by
  intro j hj
  obtain ⟨i,h⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _, by simp [secondW, h.2.2.2, width]⟩

/-- Executions match the erased first ports bijectively to the erased
second ports, independently of the matching selected from the arrays. -/
theorem erased_card (G : Graph n Δ) (t : Noncomputability.Sampling.Nomination.Trial D n) :
    (erasedX G t).card = (erasedY G t).card := by
  let f (i : Fin n) := Sum.elim (fun _ => i) id (t.2.1 i)
  let g (j : Fin n) := Sum.elim (fun _ => j) id (t.2.2 j)
  have left (i) (hi : i ∈ erasedX G t) : executes G t i (f i) := by
    obtain ⟨j,h⟩ := (mem_filter.mp hi).2
    unfold f
    rw [h.2.2.1]
    exact h
  have right (j) (hj : j ∈ erasedY G t) : executes G t (g j) j := by
    obtain ⟨i,h⟩ := (mem_filter.mp hj).2
    unfold g
    rw [h.2.2.2]
    exact h
  refine card_bij' (fun i _ => f i) (fun j _ => g j)
    (fun i hi => mem_filter.mpr ⟨mem_univ _, i, left i hi⟩)
    (fun j hj => mem_filter.mpr ⟨mem_univ _, j, right j hj⟩) ?_ ?_
  · intro i hi
    simp [g, (left i hi).2.2.2]
  · intro j hj
    simp [f, (right j hj).2.2.1]

private theorem missing_fraction (even : 2 ∣ b) (d : Draw b) :
    (missing b d : ℝ) = b * (1 - fraction d.1) := by
  rcases d with ⟨_|⟨_|_⟩,h⟩
  · simp [missing, fraction]
  · have eq : ((b - b/2 : ℕ) : ℝ) + ((b - b/2 : ℕ) : ℝ) = b := by
      exact_mod_cast (show (b - b/2) + (b - b/2) = b by omega)
    simp only [missing, fraction]
    linarith only [eq]
  · simp [missing, fraction]

private theorem stage_width (even : 2 ∣ b) (σ : Equiv.Perm (Fin n))
    (a c : Widths n) (I : Masks n) (h : Fin n → Hash b) (full : I ⊆ whole a) :
    stageBits b σ a c I h = (b : ℝ) * ((I.card : ℝ) - ∑ i ∈ I, fraction (c (σ i))) := by
  calc
    _ = ∑ i ∈ I, (b : ℝ) * (1 - fraction (c (σ i))) := by
      refine sum_congr rfl fun i hi => ?_
      rw [if_pos (full hi), missing_fraction even]
      rfl
    _ = _ := by rw [← mul_sum, sum_sub_distrib]; simp

/-- A double hit gives no saving in the first stage because the partner
is still erased. It contributes the full overlap in the second stage. -/
private theorem touched_overlap (σ : Equiv.Perm (Fin n)) (a c : Widths n) (I J : Masks n)
    (left : I ⊆ whole a) (right : J ⊆ whole c) :
    (∑ i ∈ I ∪ J.image σ.symm, fraction (a i) * fraction (c (σ i))) =
      (∑ i ∈ I, fraction (post c J (σ i))) + ∑ j ∈ J, fraction (a (σ.symm j)) := by
  rw [← sdiff_union_self_eq_union, sum_union sdiff_disjoint, sdiff_eq_filter,
    sum_filter, sum_image σ.symm.injective.injOn]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun j hj => ?_)
  · have ha : a i = some true := (mem_filter.mp (left hi)).2
    have hit : i ∈ J.image σ.symm ↔ σ i ∈ J := by simp [Equiv.symm_apply_eq]
    by_cases h : σ i ∈ J <;> simp [post, hit, h, ha, fraction]
  · have hc : c j = some true := (mem_filter.mp (right hj)).2
    simp [hc, fraction]

/-- Both stages together charge two full symbols per execution less
one overlap per touched vertex. -/
theorem touched_stages (even : 2 ∣ b) (G : Graph n Δ) (σ : Equiv.Perm (Fin n))
    (h : Tables b n) (t : Noncomputability.Sampling.Nomination.Trial D n) :
    stageBits b σ (firstW t) (post (secondW t) (erasedY G t)) (erasedX G t) h.2 +
      stageBits b σ.symm (secondW t) (firstW t) (erasedY G t) h.1 =
    (b : ℝ) * touchedLoss (firstW t) (secondW t) (erasedX G t) (erasedY G t) σ := by
  have hx := erasedX_whole G t
  have hy := erasedY_whole G t
  rw [stage_width even _ _ _ _ _ hx, stage_width even _ _ _ _ _ hy,
    touchedLoss, touched_overlap σ _ _ _ _ hx hy, erased_card G t]
  ring

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.Recovered -/
section
/-! # Deterministic observations at the two recovery stages -/

namespace Noncomputability.Sampling.Nomination
open Survival Switching Finset

variable {D : Type} {b n Δ : ℕ}

/-- Physical flags already determine the erased sets on both sides. -/
theorem erased_flags (G : Graph n Δ) (s t : Noncomputability.Sampling.Nomination.Trial D n) (e : s.2 = t.2) :
    erasedX G s = erasedX G t ∧ erasedY G s = erasedY G t := by
  obtain ⟨x,p⟩ := s
  obtain ⟨y,q⟩ := t
  change p = q at e
  subst q
  exact ⟨rfl,rfl⟩

private theorem whole_read (a : Widths n) (I : Masks n) (h : Fin n → Hash b)
    (x : Rows b n) :
    retain x (whole a \ I) = fun i => (message (draws (post a I) h) x i).1 := by
  funext i
  by_cases hi : i ∈ I <;> simp [retain, whole, message, draws, post, hi]

private theorem restore_first (a : Widths n) (I : Masks n) (h : Fin n → Hash b)
    (x y : Rows b n) (ex : retain x I = retain y I)
    (obs : message (draws (post a I) h) x = message (draws (post a I) h) y) :
    message (draws a h) x = message (draws a h) y := by
  funext i
  by_cases hi : i ∈ I
  · have same : x i = y i := by simpa [retain,hi] using congrFun ex i
    simp only [message,same]
  · simpa [message,draws,post,hi] using! congrFun obs i

/-- Before recovery the full first symbols outside the erased set are
visible, as are precisely the surviving second messages. -/
theorem recovered_first (G : Graph n Δ) (X Y : D → Rows b n) (h : D → Tables b n)
    (s t : Noncomputability.Sampling.Nomination.Trial D n) (e : ordinary G X Y h s = ordinary G X Y h t) :
    s.2 = t.2 ∧ h s.1 = h t.1 ∧
      retain (X s.1) (whole (firstW s) \ erasedX G s) =
        retain (X t.1) (whole (firstW t) \ erasedX G t) ∧
      message (draws (post (secondW s) (erasedY G s)) (h s.1).2) (Y s.1) =
        message (draws (post (secondW t) (erasedY G t)) (h t.1).2) (Y t.1) := by
  simp only [ordinary, Prod.mk.injEq] at e
  refine ⟨e.1, e.2.1, ?_, e.2.2.2⟩
  rw [whole_read _ _ (h s.1).1, whole_read _ _ (h t.1).1, e.2.2.1]

/-- Recovering the erased first symbols restores every original first
message, without requiring a matching of symbols. -/
theorem recovered_second (G : Graph n Δ) (X Y : D → Rows b n) (h : D → Tables b n)
    (s t : Noncomputability.Sampling.Nomination.Trial D n) (e : ordinary G X Y h s = ordinary G X Y h t)
    (ex : retain (X s.1) (erasedX G s) = retain (X t.1) (erasedX G t)) :
    s.2 = t.2 ∧ h s.1 = h t.1 ∧
      retain (Y s.1) (whole (secondW s) \ erasedY G s) =
        retain (Y t.1) (whole (secondW t) \ erasedY G t) ∧
      message (draws (firstW s) (h s.1).1) (X s.1) =
        message (draws (firstW t) (h t.1).1) (X t.1) := by
  simp only [ordinary, Prod.mk.injEq] at e
  refine ⟨e.1, e.2.1, ?_, ?_⟩
  · rw [whole_read _ _ (h s.1).2, whole_read _ _ (h t.1).2, e.2.2.2]
  · have fw : firstW s = firstW t := by unfold firstW; rw [e.1]
    have er := (erased_flags G s t e.1).1
    have obs := e.2.2.1
    rw [fw, er, e.2.1] at obs
    rw [er] at ex
    rw [fw, e.2.1]
    exact restore_first _ _ _ _ _ ex obs

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.ClassTransfer -/
section
/-! # Use the same adaptive matching in either orientation of Appendix B -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω : Type} [Fintype Ω] {b n : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)
    (one : ∑ t, w t = 1) (z : Ω → Arrays b n) (π : Rule b n) (K : ℝ)
    (routes : Routes (law w z) π K)

include pos one routes in
/-- Use the inverse-image form of (8) for both the selected ports and
their complements, without conditioning on the permutation. -/
theorem partners_of_routes :
    Partners w (fun t => (z t).1) (fun t => (z t).2) (fun t => π (z t)) K := by
  intro A
  let B := fun t => (A t).image (π (z t))
  have both := routes Ω w z pos one rfl B
  have eq (t) : (B t).image (π (z t)).symm = A t := by
    simp [B,image_image,Function.comp_def]
  dsimp only at both
  simp only [eq] at both
  constructor
  · refine (le_add_of_nonneg_right ?_).trans both
    rw [given, sub_nonneg]
    exact determined_bits w pos one _ _ (fun _ _ e => (Prod.mk.inj e).1)
  · refine (le_add_of_nonneg_left ?_).trans both
    rw [given, sub_nonneg]
    exact determined_bits w pos one _ _ (fun _ _ e => (Prod.mk.inj e).1)

include pos one in
theorem partners_reverse (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n))
    (matchCost : Partners w X Y σ K) :
    Partners w Y X (fun t => (σ t).symm) K := by
  intro B
  let A := fun t => (B t).image (σ t).symm
  have both := matchCost A
  have eq (t) : (A t).image (σ t) = B t := by simp [A,image_image,Function.comp_def]
  dsimp only at both
  simp only [eq] at both
  constructor
  · refine le_trans ?_ both.2
    apply given_le w pos one
    · intro s t e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact Prod.ext e₁ (congrArg Prod.swap e₂)
    · exact fun _ _ _ e => e
  · refine le_trans ?_ both.1
    apply given_le w pos one
    · intro s t e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact Prod.ext e₁ (congrArg Prod.swap e₂)
    · exact fun _ _ _ e => e

end Noncomputability.Sampling
end

/- Noncomputability.RecoverySteps -/
section
/-! # The two stages of recovery under independent nominations -/

namespace Noncomputability.Sampling.Nomination
open Control Survival Switching Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {D : Type} [Fintype D] {b n Δ : ℕ}
    (G : Graph n Δ) (base : D → ℝ) (hb : ∀ d, 0 ≤ base d)
    (X Y : D → Rows b n) (h : D → Tables b n) (σ : D → Equiv.Perm (Fin n))
    (K q κ : ℝ) (hκ : 0 < κ) (p r : Fin n → Port n → ℝ)
    (hp : Bounds p q κ) (hr : Bounds r q κ)
    (one : ∑ t, mass base p r t = 1)
    (predict : Partners (mass base p r) (fun t => X t.1) (fun t => Y t.1) (fun t => σ t.1) K)

include hb hκ hp hr one predict

/-- The erased first words are predicted from the surviving second reports. -/
theorem first_recovery :
    let w := mass base p r
    let dx := (n : ℝ)*b - given w (fun t => X t.1) (fun t => h t.1)
    given w (fun t => retain (X t.1) (erasedX G t)) (ordinary G X Y h) ≤
      (∑ t, w t * stageBits b (σ t.1) (firstW t) (post (secondW t) (erasedY G t))
        (erasedX G t) (h t.1).2) + 4*n + (Δ:ℝ)*(2*q^2/κ^2) * (3*K + 2*(dx + 6*n)) := by
  intro w dx
  refine recovery_stage w (mass_nonneg base hb hp hr) one _ _ _ K predict
    (fun t => h t.1) Prod.snd firstW (fun t => post (secondW t) (erasedY G t))
    _ (erasedX_whole G) _ _ (by positivity) (rare_X G base hb p r hp hr hκ) ?_ _ ?_
  · intro s t e
    obtain ⟨ed,ew⟩ := Prod.mk.inj e
    exact ⟨congrArg X ed,congrArg Y ed,congrArg σ ed,congrArg h ed,
      (Prod.mk.inj ew).1,(Prod.mk.inj ew).2⟩
  · intro s t e
    obtain ⟨ef,rest⟩ := recovered_first G X Y h s t e
    exact ⟨(erased_flags G s t ef).1,rest⟩

/-- The restored first words now supply the original first reports. -/
theorem second_recovery :
    let w := mass base p r
    let dy := (n : ℝ)*b - given w (fun t => Y t.1) (fun t => h t.1)
    given w (fun t => retain (Y t.1) (erasedY G t))
      (fun t => (retain (X t.1) (erasedX G t),ordinary G X Y h t)) ≤
      (∑ t, w t * stageBits b (σ t.1).symm (secondW t) (firstW t)
        (erasedY G t) (h t.1).1) + 4*n + (Δ:ℝ)*(4*q^2/κ^2) * (3*K + 2*(dy + 6*n)) := by
  intro w dy
  have rev := partners_reverse w (mass_nonneg base hb hp hr) one K _ _ _ predict
  refine recovery_stage w (mass_nonneg base hb hp hr) one _ _ _ K rev
    (fun t => h t.1) Prod.fst secondW firstW _ (erasedY_whole G)
    _ _ (by positivity) (rare_Y G base hb p r hp hr hκ) ?_ _ ?_
  · intro s t e
    obtain ⟨ed,ew⟩ := Prod.mk.inj e
    exact ⟨congrArg Y ed,congrArg X ed,congrArg (fun u => (σ u).symm) ed,
      congrArg h ed,(Prod.mk.inj ew).2,(Prod.mk.inj ew).1⟩
  · intro s t e
    obtain ⟨ex,eo⟩ := Prod.mk.inj e
    obtain ⟨ef,rest⟩ := recovered_second G X Y h s t eo ex
    exact ⟨(erased_flags G s t ef).2,rest⟩

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.RecoveryBound -/
section
/-! # The cost of the erased tuple in Appendix B -/

namespace Noncomputability.Sampling.Nomination
open Control Survival Switching Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Recovery part of (B2) for the actual nomination experiment. The same
rule is used at both stages. The public tables are independent of each
array separately. The matching itself can depend on all the symbols. -/
theorem recovery_bound {D : Type} [Fintype D] {b n Δ : ℕ} (even : 2 ∣ b)
    (G : Graph n Δ) (base : D → ℝ) (hb : ∀ d, 0 ≤ base d) (mass1 : ∑ d, base d = 1)
    (X Y : D → Rows b n) (h : D → Tables b n) (π : Rule b n) (K : ℝ)
    (routes : Routes (law base (fun d => (X d,Y d))) π K)
    (hx : ∀ a y, law base (fun d => (h d,X d)) (y,a) = law base h y * law base X a)
    (hy : ∀ a y, law base (fun d => (h d,Y d)) (y,a) = law base h y * law base Y a)
    (q κ : ℝ) (hκ : 0 < κ) (p r : Fin n → Port n → ℝ)
    (hp : Bounds p q κ) (hr : Bounds r q κ)
    (pp : ∀ i, ∑ x, p i x = 1) (rr : ∀ j, ∑ x, r j x = 1) :
    let w := mass base p r
    let σ := fun d => π (X d,Y d)
    let dx := (n : ℝ)*b - bits (law base X)
    let dy := (n : ℝ)*b - bits (law base Y)
    given w (erasedPair G X Y) (ordinary G X Y h) ≤
      (b : ℝ) * (∑ t, w t * erasedWidth G σ t) + 8*n +
        (Δ:ℝ)*(2*q^2/κ^2) * (3*K + 2*(dx + 6*n)) +
        (Δ:ℝ)*(4*q^2/κ^2) * (3*K + 2*(dy + 6*n)) := by
  intro w σ dx dy
  let z := fun t : Noncomputability.Sampling.Nomination.Trial D n => (X t.1,Y t.1)
  have one := nominal_one base mass1 p r pp rr
  have pos := mass_nonneg base hb hp hr
  have lawz : law w z = law base (fun d => (X d,Y d)) :=
    nominal_law base mass1 p r pp rr (fun d => (X d,Y d))
  have predict : Partners w (fun t => X t.1) (fun t => Y t.1) (fun t => σ t.1) K :=
    partners_of_routes w pos one z π K (lawz.symm ▸ routes)
  have cx := first_recovery G base hb X Y h σ K q κ hκ p r hp hr one predict
  have cy := second_recovery G base hb X Y h σ K q κ hκ p r hp hr one predict
  dsimp only at cx cy
  rw [nominal_given base mass1 p r pp rr X h hx] at cx
  rw [nominal_given base mass1 p r pp rr Y h hy] at cy
  unfold erasedPair
  rw [given_chain w pos one]
  refine (add_le_add cx cy).trans_eq ?_
  have widths :
      (∑ t, w t * stageBits b (σ t.1) (firstW t) (post (secondW t) (erasedY G t))
        (erasedX G t) (h t.1).2) +
      (∑ t, w t * stageBits b (σ t.1).symm (secondW t) (firstW t)
        (erasedY G t) (h t.1).1) = (b : ℝ) * (∑ t, w t * erasedWidth G σ t) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_add, touched_stages even G (σ t.1) (h t.1) t, mul_left_comm]
    rfl
  rw [← widths]
  unfold dx dy w
  ring

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.ComparisonRecovery -/
section
/-! # Two-stage recovery for the comparison experiment -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Nomination
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem combine (A x y n Δ K q κ : ℝ) (hd : 0 ≤ Δ) :
    A + Δ*(2*q^2/κ^2)*(3*K + 2*(x + 6*n)) + Δ*(4*q^2/κ^2)*(3*K + 2*(y + 6*n)) ≤
      A + Δ*(6*q^2/κ^2)*(3*K + 2*(max x y + 6*n)) := by
  let f (d : ℝ) := 3*K + 2*(d + 6*n)
  have mono : Monotone f := fun a b h =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) zero_le_two)
  have left := mul_le_mul_of_nonneg_left (mono (le_max_left x y))
    (by positivity : 0 ≤ Δ*(2*q^2/κ^2))
  have right := mul_le_mul_of_nonneg_left (mono (le_max_right x y))
    (by positivity : 0 ≤ Δ*(4*q^2/κ^2))
  refine (add_le_add (add_le_add le_rfl left) right).trans_eq ?_
  unfold f
  ring

/-- The two erasure rates add. Both stages can be charged to the larger
of the two original marginal deficits, using the same matching. -/
theorem recovery {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (valid : T.Valid q κ) (π : Rule b n) (K : ℝ)
    (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K) :
    given T.w T.V T.O ≤ T.charge π + 8*n +
      (Δ:ℝ)*(6*q^2/κ^2)*(3*K + 2*(T.defect + 6*n)) := by
  have stages := recovery_bound valid.even T.G T.base valid.pos valid.one T.X T.Y T.h π K
    routes valid.hx valid.hy q κ valid.hκ T.p T.r valid.hp valid.hr valid.pp valid.rr
  exact stages.trans (combine _ _ _ n Δ K q κ (Nat.cast_nonneg _))

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.PivotSets -/
section
/-! # Ordered classes and the observations outside each pivot class -/

namespace Noncomputability.Sampling.Pivot
open Survival Switching Nomination Finset

variable {b n m : ℕ} {side : Fin m → Bool} {σ : Equiv.Perm (Fin n)}
    {a c : Widths n} {E : Edges n} {l r tag : Ranks n m}

private theorem aligned_image (σ : Equiv.Perm (Fin n)) (aligned : ∀ i, l i = r (σ i))
    (k : Fin m) : (group l k).image σ = group r k := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _, (aligned i).symm.trans (mem_filter.mp hi).2⟩
  · intro hj
    refine mem_image.mpr ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply _⟩
    rw [aligned, σ.apply_symm_apply]
    exact (mem_filter.mp hj).2

/-- The two physical lists identify the matched sets without specifying
the pairing of their entries. -/
theorem group_partner (ord : Ordered side σ a c E l r tag) (k : Fin m) :
    (group (if side k then r else l) k).image (if side k then σ.symm else σ) =
      group (if side k then l else r) k := by
  cases hs : side k
  · exact aligned_image σ ord.aligned k
  · exact aligned_image σ.symm (l := r) (r := l)
      (fun j => by rw [ord.aligned, σ.apply_symm_apply]) k

/-- Every pivot selected at this step belongs to the corresponding class. -/
theorem subset_group (ord : Ordered side σ a c E l r tag) (k : Fin m) :
    subset (side k) E tag k ⊆ group (if side k then r else l) k := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  obtain ⟨hit,rank⟩ := mem_filter.mp he
  have step := ord.step e.1 e.2 k hit rank
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  split at step <;> rename_i hs <;> simpa [hs] using step.1

private theorem report_eq (k : Fin m) (h : Fin n → Hash b) (x x' : Rows b n)
    (absent : ∀ i, l i = some k → a i = none)
    (eq : outside l k x = outside l k x') :
    message (draws a h) x = message (draws a h) x' := by
  funext i
  by_cases inside : l i = some k
  · simp [message, draws, absent i inside]
  · have same : x i = x' i := by
      simpa [outside, retain, group, inside] using congrFun eq i
    simp only [message, same]

/-- Inside its class the pivot side has no ordinary observation. Its
entire ordinary report is therefore determined by the outside words. -/
theorem outside_report (ord : Ordered side σ a c E l r tag) (k : Fin m)
    (h : Tables b n) {x y x' y' : Rows b n} (eq : hidden l r k x y = hidden l r k x' y') :
    message (draws (if side k then c else a) (if side k then h.2 else h.1))
        (if side k then y else x) =
      message (draws (if side k then c else a) (if side k then h.2 else h.1))
        (if side k then y' else x') := by
  cases hs : side k
  · exact report_eq k h.1 x x' (fun i hi => ord.zeroX i k hi hs) (Prod.mk.inj eq).1
  · exact report_eq k h.2 y y' (fun j hj => ord.zeroY j k hj hs) (Prod.mk.inj eq).2

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PivotInfo -/
section
/-! # The side information of each pivot class satisfies the selection hypotheses -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Experiment
variable {Ω F : Type} {b n m : ℕ} (P : Experiment Ω F b n m) (ok : P.valid) (k : Fin m)
include ok

/-- In either orientation the labels determine the index sets, without
enumerating matched pairs. Ordinary observations on the pivot side
contain no extra information once the outside symbols are given. -/
theorem class_info :
    ClassRead (P.src k) (P.dst k) (P.perm k) P.h P.labels (P.J k) (P.drawAt k) (P.U k) := by
  have partner (t) : (P.J k t).image (P.perm k t) =
      group (if P.side k then P.l t else P.r t) k := by
      cases hs : P.side k <;> simpa [perm,J,hs] using group_partner (ok t) k
  constructor
  · intro s t eh ec
    obtain ⟨el,er,ea,eb⟩ : P.l s = P.l t ∧ P.r s = P.r t ∧ P.a s = P.a t ∧ P.c s = P.c t :=
      by simpa only [labels,Prod.mk.injEq] using ec
    rw [partner,partner]
    simp only [J,drawAt,el,er,ea,eb,eh,and_self]
  · intro s t e
    obtain ⟨eh,e⟩ := Prod.mk.inj e
    obtain ⟨ec,e⟩ := Prod.mk.inj e
    have eo := (Prod.mk.inj e).2
    refine ⟨eh,ec,?_⟩
    cases hs : P.side k
    · simpa [drawAt,dst,hs] using (Prod.mk.inj eo).2
    · simpa [drawAt,dst,hs] using (Prod.mk.inj eo).1
  · intro s t eh ec ex ey em
    obtain ⟨el,er,ea,eb⟩ : P.l s = P.l t ∧ P.r s = P.r t ∧ P.a s = P.a t ∧ P.c s = P.c t :=
      by simpa only [labels,Prod.mk.injEq] using ec
    rw [partner,partner] at ey
    have hx : hidden (P.l s) (P.r s) k (P.X s) (P.Y s) =
        hidden (P.l t) (P.r t) k (P.X t) (P.Y t) := by
      cases hs : P.side k
      · simp [src,dst,J,hs] at ex ey
        exact Prod.ext ex ey
      · simp [src,dst,J,hs] at ex ey
        exact Prod.ext ey ex
    refine Prod.ext eh (Prod.ext ec (Prod.ext hx ?_))
    rw [← el,← er] at hx
    have other := outside_report (ok s) k (P.h s) hx
    change P.output s = P.output t
    unfold output reports
    rw [← eh,← ea,← eb]
    cases hs : P.side k
    · simp [hs] at other
      simp [drawAt,dst,hs,← eh,← eb] at em
      exact Prod.ext other em
    · simp [hs] at other
      simp [drawAt,dst,hs,← eh,← ea] at em
      exact Prod.ext em other

end Experiment

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PivotDecode -/
section
/-! # Decoding a class of pivots from the retained differences -/

namespace Noncomputability.Sampling.Pivot
open Survival Nomination Finset

variable {b n m : ℕ} {side : Fin m → Bool} {σ : Equiv.Perm (Fin n)}
    {a c : Widths n} {E : Edges n} {l r tag : Ranks n m} {x y x' y' : Rows b n}

private theorem outside_eq {i : Fin n} {k : Fin m} (eq : outside l k x = outside l k x')
    (ne : l i ≠ some k) : x i = x' i := by
  simpa [outside, retain, group, ne] using congrFun eq i

/-- Every edge of an earlier class has both endpoints outside this class. -/
theorem earlier_block (ord : Ordered side σ a c E l r tag) (k : Fin m)
    (eq : hidden l r k x y = hidden l r k x' y') (s : Fin m) (lt : s < k) :
    block tag s (diffs E x y) = block tag s (diffs E x' y') := by
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq
  funext ⟨i,j⟩
  by_cases ht : tag i = some s
  · by_cases he : (i,j) ∈ E
    · have step := ord.step i j s he ht
      have other {v : Option (Fin m)} (h : earlier v s) : v ≠ some k :=
        fun e => lt_asymm lt (h k e)
      have current {v : Option (Fin m)} (h : v = some s) : v ≠ some k :=
        fun e => lt.ne (Option.some.inj (h.symm.trans e))
      have both : l i ≠ some k ∧ r j ≠ some k := by
        split at step
        · exact ⟨other step.2, current step.1⟩
        · exact ⟨current step.1, other step.2⟩
      simp only [block, diffs, outside_eq ex both.1, outside_eq ey both.2]
    · simp [block, diffs, he]
  · simp [block, ht]

/-- The opposite symbol of a pivot is outside the class. The difference
therefore determines the pivot, on either side of the comparison. -/
theorem pivot_decode (ord : Ordered side σ a c E l r tag) (k : Fin m)
    (eq : hidden l r k x y = hidden l r k x' y')
    (same : block tag k (diffs E x y) = block tag k (diffs E x' y')) :
    retain (if side k then y else x) (subset (side k) E tag k) =
      retain (if side k then y' else x') (subset (side k) E tag k) := by
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq
  funext u
  by_cases hu : u ∈ subset (side k) E tag k
  · rw [retain, retain, if_pos hu, if_pos hu]
    obtain ⟨⟨i,j⟩, he, rfl⟩ := mem_image.mp hu
    obtain ⟨edge,ht⟩ := mem_filter.mp he
    have step := ord.step i j k edge ht
    have delta : x i - y j = x' i - y' j := by
      simpa [block, diffs, edge, ht] using congrFun same (i,j)
    have other {v : Option (Fin m)} (h : earlier v k) : v ≠ some k :=
      fun e => lt_irrefl k (h k e)
    cases h : side k <;> simp only [h, Bool.false_eq_true, if_false, if_true] at step ⊢
    · rw [outside_eq ey (other step.2)] at delta
      exact sub_left_inj.mp delta
    · rw [outside_eq ex (other step.2)] at delta
      exact sub_right_inj.mp delta
  · simp [retain,hu]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PivotPrefix -/
section
/-! # Reading all earlier differences without knowing the matching -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Experiment
variable {Ω F : Type} {b n m : ℕ} (P : Experiment Ω F b n m) (ok : P.valid) (k : Fin m)
include ok

/-- The registers used in the selection estimate determine all earlier
difference blocks. The current block also gives the selected pivots. -/
theorem read_prefix (s t : Ω) (eu : P.U k s = P.U k t) (eg : P.marks s = P.marks t) :
    P.revealed k s = P.revealed k t ∧
      (P.part k s = P.part k t → P.pivots k s = P.pivots k t) := by
  obtain ⟨ef,et⟩ := Prod.mk.inj eg
  have ee : P.E s = P.E t := congrArg P.edges ef
  obtain ⟨eh,el,ex,eo⟩ : P.h s = P.h t ∧ P.labels s = P.labels t ∧
      hidden (P.l s) (P.r s) k (P.X s) (P.Y s) =
        hidden (P.l t) (P.r t) k (P.X t) (P.Y t) ∧ P.output s = P.output t := by
    simpa only [U,Prod.mk.injEq] using eu
  obtain ⟨el,er⟩ : P.l s = P.l t ∧ P.r s = P.r t :=
    ⟨(Prod.mk.inj el).1,(Prod.mk.inj (Prod.mk.inj el).2).1⟩
  rw [← el,← er] at ex
  constructor
  · refine Prod.ext (Prod.ext ef (Prod.ext eh eo)) (Prod.ext et ?_)
    change (fun i : Fin k.val => P.part (Fin.castLE k.isLt.le i) s) =
      (fun i : Fin k.val => P.part (Fin.castLE k.isLt.le i) t)
    funext i
    unfold part W
    rw [← et,← ee]
    exact earlier_block (ok s) k ex _ i.isLt
  · intro e
    unfold part W at e
    rw [← et,← ee] at e
    unfold pivots I src
    rw [← et,← ee]
    exact pivot_decode (ok s) k ex e

/-- The conditioning of the actual chain can be enlarged to the outside
data. Each difference is then invertible in its pivot argument. -/
theorem pivot_entropy [Fintype Ω] [Fintype F] [DecidableEq F]
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1) :
    given w (P.pivots k) (fun t => (P.U k t,P.marks t)) ≤ given w (P.part k) (P.revealed k) := by
  apply given_le w pos one
  · intro s t e
    exact (P.read_prefix ok k s t (Prod.mk.inj e).1 (Prod.mk.inj e).2).1
  · intro s t e
    exact (P.read_prefix ok k s t (Prod.mk.inj e).1 (Prod.mk.inj e).2).2

end Experiment

end Noncomputability.Sampling.Pivot
end


