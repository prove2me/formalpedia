-- Prove2me | Definitions.hex_05.hex_fb.Def_NCEntropy17
-- name    : NCEntropy17
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:15.148021+00:00
-- url     : https://prove2.me/theorems/05fb0257-60b9-5d86-83ab-e49d2616ada2
-- title:
--   From the control measurements to marginal entropy
-- statement:
--   The single-port entropy inequality extends to complete arrays by conditioning on earlier observations. The mutual information bounds for the measured controls constrain the entropy cost of averaging over the graph factors, the controls and the payload. This bounds the deficit of the entire marginal from maximal entropy in terms of the excess output entropy of the ordinary masks.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ArrayStep, Noncomputability.SelectBases, Noncomputability.ArrayRigidity, Noncomputability.ControlSums.

import Definitions.hex_cc.hex_09.Def_NCEntropy16

/- Noncomputability.ArrayStep -/
section
/-! # Tensorizing the linear control inequality -/
namespace Noncomputability.Control
open Sharing RandomPair Finset

variable {r n : ℕ} (p : Past r n → ℝ)
    (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (v : Past r n → Record r → ℝ) (hv : ∀ t c, 0 ≤ v t c)
    (norm : ∀ t, ∑ c, v t c = 1) (P : Past r (n+1) → ℝ)
    (step : ∀ t c, P (Fin.cons c t) = p t * v t c)

include hp one hv norm step in
theorem observed_step (f : Record r → Word r) :
    observed p f + ∑ t, p t * bits (law (v t) f) ≤ observed P f := by
  have pos (t b) : 0 ≤ law (v t) f b :=
    sum_nonneg fun c _ => by split <;> simp [hv]
  have mass (t) : ∑ b, law (v t) f b = 1 := by
    unfold law
    rw [sum_comm]
    simpa using norm t
  unfold observed
  rw [array_law p v P step f]
  exact prefix_le p hp one (fun t => law (v t) f) pos mass (fun t i => f (t i))

include hp one hv norm step in
theorem score_step (L : Fin 5 → Change (Word r)) :
    arrayScore L p + ∑ t, p t * portScore L (v t) ≤ arrayScore L P := by
  have obs := observed_step p hp one v hv norm P step
  have five := sum_le_sum (s := univ) fun k _ => obs (readSum (L k))
  rw [sum_add_distrib, sum_comm (f := fun k t => p t * bits (law (v t) (readSum (L k))))] at five
  simp_rw [← mul_sum] at five
  have chain : bits P = bits p + ∑ t, p t * bits (v t) := by
    rw [array_bits p v P step, prefix_eq p v norm]
  unfold arrayScore portScore
  simp only [mul_sub, mul_add, mul_left_comm (p _) (1340 : ℝ), mul_left_comm (p _) (1407 : ℝ),
    mul_left_comm (p _) (2067 : ℝ), mul_left_comm (p _) (16 : ℝ), mul_left_comm (p _) (2077 : ℝ),
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [obs readX, obs readZ, obs readY, obs readW, five, chain]

end Noncomputability.Control
end

/- Noncomputability.SelectBases -/
section
/-!
# One deterministic string of measurement bases

We choose a basis using the average over the entire prefix law.
No choice depends on which outcomes occur.
-/
namespace Noncomputability.Control
open Sharing RandomPair Finset

private theorem empty_bits {A : Type} [Fintype A] (p : (Fin 0 → A) → ℝ)
    (one : ∑ x, p x = 1) : bits p = 0 := by
  rw [Fintype.sum_unique] at one
  rw [bits, Fintype.sum_unique, one]
  simp [QIT.xlog2, QIT.log2]

private theorem empty_score {r : ℕ} (L : Fin 5 → Change (Word r)) (p : Past r 0 → ℝ)
    (one : ∑ t, p t = 1) : arrayScore L p = 0 := by
  have zero (f : Record r → Word r) : observed p f = 0 := by
    apply empty_bits
    unfold law
    rw [sum_comm]
    simp only [if_pos (Subsingleton.elim _ _), Fintype.sum_unique] at one ⊢
    exact one
  simp only [arrayScore, zero, empty_bits p one, sum_const_zero]
  ring

theorem select_bases {r : ℕ} (L : Fin 5 → Change (Word r))
    (bound : ∀ v : Port r, 2 * (3 * (r : ℝ)) ≤ ∑ a, portScore L (recordLaw v.q v.P a))
    {N : ℕ} (π : Process r N) :
    ∃ a, 3 * (r : ℝ) * N ≤ arrayScore L (π.prob N a) := by
  suffices ∀ n, n ≤ N → ∃ a, 3 * (r : ℝ) * n ≤ arrayScore L (π.prob n a) from
    this N le_rfl
  intro n
  induction n with
  | zero =>
    intro h
    refine ⟨fun _ => false, ?_⟩
    rw [empty_score _ _ (π.mass 0 h _)]
    simp
  | succ n ih =>
    intro h
    have hn : n ≤ N := Nat.le_of_succ_le h
    obtain ⟨a,ha⟩ := ih hn
    obtain ⟨v,step⟩ := π.next n h a
    let gain (b : Bool) := ∑ t, π.prob n a t * portScore L (recordLaw (v t).q (v t).P b)
    have avg : 2 * (3 * (r : ℝ)) ≤ gain true + gain false := by
      have k := sum_le_sum (s := univ) fun t _ =>
        mul_le_mul_of_nonneg_left (bound (v t)) (π.nonneg n hn a t)
      simpa only [Fintype.sum_bool, mul_add, sum_add_distrib, ← sum_mul,
        π.mass n hn a, one_mul, gain] using k
    have choose : ∃ b, 3 * (r : ℝ) ≤ gain b := by
      by_cases yes : 3 * (r : ℝ) ≤ gain true
      · exact ⟨true, yes⟩
      · exact ⟨false, by linarith only [yes, avg]⟩
    obtain ⟨b,hb⟩ := choose
    refine ⟨Fin.cons b a, ?_⟩
    rw [Nat.cast_succ, mul_add, mul_one]
    exact (add_le_add ha hb).trans (score_step _ (π.nonneg n hn a) (π.mass n hn a)
      (fun t => recordLaw (v t).q (v t).P b) (fun t => record_pos (v t) b)
      (fun t => record_mass (v t) b) _ (step b) L)

end Noncomputability.Control
end

/- Noncomputability.ArrayRigidity -/
section
/-!
# Control rigidity at every length

The X and Z settings are fixed. The entropy inequality selects one
string of Y settings. Comparisons between arrays then give the lower
bound for any specified string of Y settings.
-/
namespace Noncomputability.Control
open Sharing RandomPair

variable {r N : ℕ} (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (π : Process r N)

include first expand in
theorem array_rigidity :
    ∃ a, let p := π.prob N a
         3 * (r : ℝ) * N + 2077 * bits p ≤
           1340 * (observed p readX + observed p readZ) + 1407 * observed p readW +
           2067 * observed p readY + 16 * ∑ k, observed p (readSum (L k)) := by
  obtain ⟨a,h⟩ := select_bases L (port_score L first expand) π
  exact ⟨a, le_sub_iff_add_le.mp h⟩

include first expand in
theorem control_entropy (E C : ℝ)
    (stable : ∀ a b, observed (π.prob N a) readX = observed (π.prob N b) readX ∧
      observed (π.prob N a) readZ = observed (π.prob N b) readZ ∧
      observed (π.prob N a) readW = observed (π.prob N b) readW)
    (compare : ∀ a, let p := π.prob N a
      observed p readW ≤ observed p readY + E ∧
      (∀ k, observed p (readSum (L k)) ≤ observed p readZ + E) ∧
      observed p readY ≤ observed p readX + E + C ∧
      observed p readY ≤ observed p readZ + E + C)
    (corr : ∀ a, let p := π.prob N a
      observed p readX + observed p readY + observed p readZ ≤ bits p + C) :
    ∀ b, 3 * (r : ℝ) * N - bits (π.prob N b) ≤ 2883 * E + 3474 * C := by
  intro b
  obtain ⟨a,h⟩ := array_rigidity L first expand π
  obtain ⟨sx,sz,sw⟩ := stable a b
  obtain ⟨w,s,x,z⟩ := compare a
  have s' := Finset.sum_le_sum (s := Finset.univ) fun k _ => s k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at s'
  have target := (compare b).1
  have ca := corr a
  have cb := corr b
  dsimp only at h ca cb
  rw [← sw] at target
  rw [← sx, ← sz] at cb
  linarith only [h,w,s',x,z,target,ca,cb]

end Noncomputability.Control
end

/- Noncomputability.ControlSums -/
section
/-! # Sum entropy from total correlation

The pair of arrays X and Z determines W. Whenever a further array
recovers Y from X and Z, the three arrays recover the full sample.
-/

namespace Noncomputability.Control
open Sharing RandomPair

variable {r n : ℕ} (p : Past r n → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
  (C : ℝ) (corr : observed p readX + observed p readY + observed p readZ ≤ bits p + C)

include hp one corr

/-- Replacing Y by an observation that recovers Y given X and Z loses
at most the total correlation of X, Y and Z. -/
theorem y_le_observed (f : Record r → Word r)
    (recover : ∀ t u, readX t = readX u → readZ t = readZ u → f t = f u → readY t = readY u) :
    observed p readY ≤ observed p f + C := by
  let X (t : Past r n) (i : Fin n) := readX (t i)
  let Z (t : Past r n) (i : Fin n) := readZ (t i)
  let S (t : Past r n) (i : Fin n) := f (t i)
  have inj : Function.Injective (fun t => (S t, (X t, Z t))) := by
    intro t u h
    obtain ⟨hs, hxz⟩ := Prod.mk.inj h
    obtain ⟨hx, hz⟩ := Prod.mk.inj hxz
    funext i
    have ax : readX (t i) = readX (u i) := congrFun hx i
    have az : readZ (t i) = readZ (u i) := congrFun hz i
    have ay := recover _ _ ax az (congrFun hs i)
    have aw : (t i).1 = (u i).1 := by
      change (t i).1 - readX (t i) = (u i).1 - readX (u i) at az
      rw [ax] at az
      simpa only [sub_add_cancel] using congrArg (fun v => v + readX (u i)) az
    exact Prod.ext aw (Prod.ext ax ay)
  have bound := shared_info p hp one S (fun t => (X t, Z t)) (fun _ => ())
    (fun _ => ()) (fun _ => ()) (fun _ => rfl) (fun _ => rfl) inj
  have trivial_bits : bits (law p (fun _ => ())) = 0 := by
    simp [bits, law, one, QIT.xlog2, QIT.log2]
  rw [trivial_bits, zero_add] at bound
  have joint : bits p ≤ observed p f + (observed p readX + observed p readZ) :=
    bound.trans (add_le_add le_rfl (observed_pair p hp one X Z))
  linarith only [corr, joint]

/-- Either Y + Z or X + Y, together with X and Z, recovers Y. -/
theorem y_le_sums :
    observed p readY ≤ observed p (fun t => readY t + readZ t) + C ∧
    observed p readY ≤ observed p (readSum (LinearEquiv.refl (ZMod 2) (Word r))) + C := by
  constructor
  · apply y_le_observed p hp one C corr
    intro t u _ hz h
    change readY t + readZ t = readY u + readZ u at h
    rw [hz] at h
    exact add_right_cancel h
  · apply y_le_observed p hp one C corr
    intro t u hx _ h
    change readX t + readY t = readX u + readY u at h
    rw [hx] at h
    exact add_left_cancel h

end Noncomputability.Control
end

/- Noncomputability.Helper -/
section
/-!
# Comparing a control sum with the opposite basis on the unused control

Write A = Θ + U and B = (U,V + RΘ). The pair (Θ,A) determines (Θ,U).
The pair (B,V) determines (A,B), since R is invertible. Subadditivity
and the two measured mutual informations therefore suffice.
-/
namespace Noncomputability.Control

variable {T G : Type} [Fintype T] [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem helper_compare (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (θ u v : T → G) (R : G ≃ G) :
    bits (law p u) - bits (law p v) ≤ mutualBits p θ u +
      mutualBits p (fun t => θ t + u t) (fun t => (u t, v t + R (θ t))) := by
  let A (t) := θ t + u t
  let B (t) := (u t, v t + R (θ t))
  have first : bits (law p (fun t => (θ t, u t))) ≤ bits (law p θ) + bits (law p A) := by
    refine le_trans (determined_bits p hp one _ (fun t => (θ t, A t)) ?_)
      (observed_pair p hp one θ A)
    intro t s h
    obtain ⟨same,hA⟩ := Prod.mk.inj h
    unfold A at hA
    rw [same] at hA
    exact Prod.ext same (add_left_cancel hA)
  have second : bits (law p (fun t => (A t, B t))) ≤ bits (law p B) + bits (law p v) := by
    refine le_trans (determined_bits p hp one _ (fun t => (B t, v t)) ?_)
      (observed_pair p hp one B v)
    intro t s h
    obtain ⟨hB,same⟩ := Prod.mk.inj h
    refine Prod.ext ?_ hB
    obtain ⟨hu,hv⟩ := Prod.mk.inj hB
    rw [same] at hv
    exact congrArg₂ (· + ·) (R.injective (add_left_cancel hv)) hu
  change _ ≤ mutualBits p θ u + mutualBits p A B
  unfold mutualBits
  linarith only [first,second]

theorem helper_bound (p : T → ℝ) (u v : T → G) (δ : ℝ) (h : helperLaw p u v δ) :
    bits (law p u) ≤ bits (law p v) + 2 * δ := by
  obtain ⟨q,R,hq,one,pair,c,d⟩ := h
  have left := congrArg (fun m : G × G → ℝ => law m Prod.fst) pair
  have right := congrArg (fun m : G × G → ℝ => law m Prod.snd) pair
  simp only [observe_twice] at left right
  have k := (helper_compare q hq one Prod.fst (fun t => t.2.1) (fun t => t.2.2) R).trans
    (add_le_add c d)
  rw [left,right] at k
  linarith only [k]

end Noncomputability.Control
end

/- Noncomputability.Stable -/
section
/-! # Observations of arrays with fixed X,Z law and bounded mutual information -/

namespace Noncomputability.Control

variable {r n : ℕ}

/-- The joint law of X and Z fixes the laws of both words and their sum. -/
theorem array_stable (p q : Past r n → ℝ)
    (h : law p (fun t => (arrayRead readX t, arrayRead readZ t)) =
      law q (fun t => (arrayRead readX t, arrayRead readZ t))) :
    observed p readX = observed q readX ∧ observed p readZ = observed q readZ ∧
      observed p readW = observed q readW := by
  have same (g : BlockWord r n × BlockWord r n → BlockWord r n) :
      bits (law p (fun t => g (arrayRead readX t, arrayRead readZ t))) =
      bits (law q (fun t => g (arrayRead readX t, arrayRead readZ t))) := by
    simpa only [observe_twice] using congrArg (fun a => bits (law a g)) h
  refine ⟨same Prod.fst, same Prod.snd, ?_⟩
  have sum_eq (t : Past r n) : arrayRead readX t + arrayRead readZ t = arrayRead readW t := by
    funext i
    change (t i).2.1 + ((t i).1 - (t i).2.1) = (t i).1
    rw [add_comm, sub_add_cancel]
  have w := same (fun z => z.1 + z.2)
  simp only [sum_eq] at w
  exact w

/-- Two applications of the information bound pay for the difference
between the sum of the three marginal entropies and the record entropy. -/
theorem array_correlation (p : Past r n → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (δ : ℝ) (xz : mutualBits p (arrayRead readX) (arrayRead readZ) ≤ δ)
    (y : mutualBits p (fun t => (arrayRead readX t, arrayRead readZ t)) (arrayRead readY) ≤ δ) :
    observed p readX + observed p readY + observed p readZ ≤ bits p + 2 * δ := by
  have joint := determined_bits p hp one
    (fun t => ((arrayRead readX t, arrayRead readZ t), arrayRead readY t)) id
    (fun t u e => by change t = u at e; rw [e])
  have ident : law p id = p := by
    funext t
    rw [law, Finset.sum_eq_single t]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  rw [ident] at joint
  unfold mutualBits at xz y
  change bits (law p (arrayRead readX)) + bits (law p (arrayRead readY)) +
    bits (law p (arrayRead readZ)) ≤ bits p + 2 * δ
  linarith only [xz, y, joint]

end Noncomputability.Control
end

/- Noncomputability.MeasuredControls -/
section
/-!
# Rigidity from measured mutual informations

Fix the X and Z basis strings. For each Y string, take the measured
correlation bounds for two control cuts and for each of the seven
helper routes. No equality of the entropies is assumed.
-/
namespace Noncomputability.Control
open Sharing RandomPair

theorem measured_controls {r N : ℕ} (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (π : Process r N) (δ : ℝ)
    (stable : ∀ a b,
      law (π.prob N a) (fun t => (arrayRead readX t, arrayRead readZ t)) =
      law (π.prob N b) (fun t => (arrayRead readX t, arrayRead readZ t)))
    (cuts : ∀ a, let p := π.prob N a
      mutualBits p (arrayRead readX) (arrayRead readZ) ≤ δ ∧
      mutualBits p (fun t => (arrayRead readX t, arrayRead readZ t)) (arrayRead readY) ≤ δ)
    (helpers : ∀ a, let p := π.prob N a
      helperLaw p (arrayRead readW) (arrayRead readY) δ ∧
      helperLaw p (arrayRead (fun t => readY t + readZ t)) (arrayRead readX) δ ∧
      ∀ k, helperLaw p (arrayRead (readSum (L k))) (arrayRead readZ) δ) :
    ∀ b, 3 * (r : ℝ) * N - bits (π.prob N b) ≤ 12714 * δ := by
  have corr (a) := array_correlation _ (π.nonneg N le_rfl a) (π.mass N le_rfl a) δ
    (cuts a).1 (cuts a).2
  have compare (a) :
      let p := π.prob N a
      observed p readW ≤ observed p readY + 2 * δ ∧
      (∀ k, observed p (readSum (L k)) ≤ observed p readZ + 2 * δ) ∧
      observed p readY ≤ observed p readX + 2 * δ + 2 * δ ∧
      observed p readY ≤ observed p readZ + 2 * δ + 2 * δ := by
    obtain ⟨w,y,s⟩ := helpers a
    obtain ⟨yx,yz⟩ := y_le_sums _ (π.nonneg N le_rfl a) (π.mass N le_rfl a) _ (corr a)
    refine ⟨helper_bound _ _ _ _ w, fun k => helper_bound _ _ _ _ (s k), ?_, ?_⟩
    · exact yx.trans (add_le_add_left (helper_bound _ _ _ _ y) _)
    · rw [← first] at yz
      exact yz.trans (add_le_add_left (helper_bound _ _ _ _ (s 0)) _)
  intro b
  exact (control_entropy L first expand π (2 * δ) (2 * δ)
    (fun a c => array_stable _ _ (stable a c)) compare corr b).trans_eq (by ring)

end Noncomputability.Control
end

/- Noncomputability.WaveEntropy -/
section
/-!
# The measured control inequality for arbitrary entangled inputs

A purifying register is permitted. The hypotheses concern the two
measured control cuts and seven helper measurements. The conclusion
holds for every string of computational and Walsh bases on Y.
-/
namespace Noncomputability.Control
open Sharing RandomPair

theorem wave_entropy {r n : ℕ} {E : Type} [Fintype E] (ψ : E → Past r n → ℂ)
    (unit : ∑ e, ∑ t, Complex.normSq (ψ e t) = 1)
    (L : Fin 5 → Change (Word r)) (first : L 0 = LinearEquiv.refl _ _)
    (expand : Expander.Expands L) (δ : ℝ)
    (cuts : ∀ a, let p := born ψ a
      mutualBits p (arrayRead readX) (arrayRead readZ) ≤ δ ∧
      mutualBits p (fun t => (arrayRead readX t, arrayRead readZ t)) (arrayRead readY) ≤ δ)
    (helpers : ∀ a, let p := born ψ a
      helperLaw p (arrayRead readW) (arrayRead readY) δ ∧
      helperLaw p (arrayRead (fun t => readY t + readZ t)) (arrayRead readX) δ ∧
      ∀ k, helperLaw p (arrayRead (readSum (L k))) (arrayRead readZ) δ) :
    ∀ a, 3 * (r : ℝ) * n - bits (born ψ a) ≤ 12714 * δ := by
  obtain ⟨π, endLaw⟩ := wave_process ψ unit
  have bound := measured_controls L first expand π δ
  rw [endLaw] at bound
  exact bound (born_stable ψ) cuts helpers

end Noncomputability.Control
end

/- Noncomputability.QuantumControls -/
section
/-! # From quantum mutual information to control entropy

The vector may entangle all ports with one another, the remaining
registers P and the discarded system D. All cuts use the same vector.
-/
namespace Noncomputability.Control
open Sharing RandomPair
set_option synthInstance.maxSize 8192

set_option maxHeartbeats 1200000 in
theorem quantum_controls {r n : ℕ} {D P : Type} [Fintype D] [Fintype P] [DecidableEq P]
    (ψ : D × Extra r n P → Past r n → ℂ)
    (unit : ∑ e, ∑ t, Complex.normSq (ψ e t) = 1)
    (L : Fin 5 → Change (Word r)) (w : Fin 56 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (x z : Fin n → Bool) (δ : ℝ)
    (cuts : ∀ a, allCuts (P := P) L w (settings x z a)
      (fun s => CutBound (rotated ψ a) s δ)) :
    ∀ a, 3 * (r : ℝ) * n - bits (born ψ a) ≤ 12714 * δ := by
  refine wave_entropy ψ unit L first expand δ ?_ ?_
  · intro a
    obtain ⟨one,two,_⟩ := cuts a
    have h := control_cuts (rotated ψ a) (xyzSplit r n) δ one two
    rw [rotated_law] at h
    exact h
  · intro a
    obtain ⟨_,_,all,graphs⟩ := cuts a
    have h (s : Graph.Route) := graph_law (rotated ψ a)
      (pick r P (selected (settings x z a) s)) (routeSplit L s)
      (corrMap w (selected (settings x z a) s)) δ all (graphs s)
    simp only [rotated_law] at h
    exact ⟨h (.inl 0), h (.inl 1), fun k => h (.inr k)⟩

end Noncomputability.Control
end

/- Noncomputability.Commutant -/
section
/-!
# Equation (3) for the ordinary mask on n ports

The choice of Kraus operators precedes the choice of the joint pure input.
Only the block count and the bound on single-port nullities are assumed.
The left side is the mutual information of the actual input marginal.
The right side averages conditional entropy at a fixed flag. Both are in bits.
-/
namespace Noncomputability.Mask
open Nonadditivity Channels FlagEntropy Sharing Smoothing Finset

private theorem conditional_mean {F I : Type} [Fintype F] [Fintype I] [DecidableEq I]
    {b : ℕ} (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1)
    (σ : F → Entropy.DensityMatrix (I × Word b)) :
    (∑ f, p f * (σ f).vonNeumann) - b * Real.log 2 ≤
      (∑ f, p f * (toState (σ f)).conditionalEntropy) * Real.log 2 := by
  have hb (f) : (toState (σ f)).marginalB.vonNeumann ≤ (b : ℝ) := by
    refine (toState (σ f)).marginalB.vonNeumann_le_log_card.trans_eq ?_
    rw [QIT.log2]
    simp only [Word, Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_pow,Nat.cast_ofNat, Real.log_pow]
    exact mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'
  calc
    _ = ∑ f, p f * ((σ f).vonNeumann - b * Real.log 2) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, one,one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun f _ => ?_
      rw [mul_assoc, QIT.State.conditionalEntropy_eq, sub_mul, toState_entropy]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (hb f) (Real.log_pos one_lt_two).le) _) (hp f)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000 in
theorem commutant_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Label d ≃+ Survival.Label b 1)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity d e S ≤ 240) (n : ℕ)
    (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    ∃ (K : Type) (_ : Fintype K)
      (A : Flag (portWidths d n) → KrausChannel ((I × J) × Word (b*n)) (I × Word (b*n)) K),
      Implements (portWidths d n) (flatEquiv d e n) A ∧
      ∀ (ψ : I × J → EuclideanSpace ℂ (Word (b*n)))
        (hu : ∑ z : (I × J) × Word (b*n), Complex.normSq (ψ z.1 z.2) = 1)
        (ρ : QIT.State (I × J)), (∀ i k, ρ.matrix i k = ∑ u, ψ i u * star (ψ k u)) →
        let u := pureState (fun z : (I × J) × Word (b*n) => ψ z.1 z.2) hu
        QIT.mutualInformation ρ ≤ 2 * (∑ g, weight (portWidths d n) g *
          (toState ((A g).output u)).conditionalEntropy) + 360 * n := by
  let w := portWidths d n
  let f := flatEquiv d e n
  have count : Fintype.card (Fin n × Ω) = 60*n := by
    rw [Fintype.card_prod,Fintype.card_fin,hc,Nat.mul_comm]
  obtain ⟨K,fk,A,act⟩ := implements_mask w f I J
  refine ⟨K,fk,A,act,?_⟩
  intro ψ hu ρ hρ
  let u := pureState (flattenKet ψ) hu
  have hψ : mass ψ = 1 := (flatten_mass ψ).symm.trans hu
  have h := decoupling w f n count (flat_small d e small n) A act ψ hu
    (leftState ψ hψ) (rightState ψ hψ) (restState ψ hψ) rfl rfl rfl
  have c := conditional_mean (weight w) (weight_nonneg w) (weight_sum w)
    (fun g => (A g).output u)
  apply le_of_mul_le_mul_right _ (Real.log_pos one_lt_two)
  rw [input_mutual ψ hψ ρ hρ]
  refine h.trans ?_
  rw [add_mul,mul_assoc (2 : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left c (by norm_num)) le_rfl

end Noncomputability.Mask
end

/- Noncomputability.GraphMasks -/
section
/-!
# Concrete ordinary mask estimates

Choose the control maps and all helper matrices before the number of
ports, the reference, or the input is specified. The first estimate
holds for arbitrary mixed states. The second is (3) for a pure input.
-/
namespace Noncomputability.Graph
open Nonadditivity Channels FlagEntropy Sharing ReferencePurity RealPauli

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4000
set_option maxHeartbeats 900000 in
theorem graph_masks (b : ℕ) (hb : 8 ≤ b) :
    ∃ (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b)),
      L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
      (∀ i, Mask.nullity (widths b) (physical L w) {i} = 0) ∧
      (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
      ∀ n : ℕ,
      let d := Mask.portWidths (widths b) n
      let e := physical L w
      let B := Survival.Rows (total b) n
      (∃ U : Mask.Dual d → unitary (Matrix B B ℂ),
        ∀ (E : Type) [Fintype E] [DecidableEq E] (ρ : QIT.State (E × B)),
        let σ := fun g => twirlState U (Mask.erase d g) ρ
        MaskAction (fun x => W (Mask.portEquiv (widths b) e n x)) ρ σ (Mask.keep d) ∧
        ((total b*n : ℕ) : ℝ) - 180*n ≤ ∑ g, Mask.weight d g * (σ g).vonNeumann) ∧
      ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
        ∃ (K : Type) (_ : Fintype K)
          (A : Mask.Flag d → KrausChannel ((I × J) × Word (total b*n)) (I × Word (total b*n)) K),
          Mask.Implements d (Mask.flatEquiv (widths b) e n) A ∧
          ∀ (ψ : I × J → EuclideanSpace ℂ (Word (total b*n)))
            (hu : ∑ z : (I × J) × Word (total b*n), Complex.normSq (ψ z.1 z.2) = 1)
            (ρ : QIT.State (I × J)), (∀ i k, ρ.matrix i k = ∑ u, ψ i u * star (ψ k u)) →
            let u := pureState (fun z : (I × J) × Word (total b*n) => ψ z.1 z.2) hu
            QIT.mutualInformation ρ ≤ 2 * (∑ g, Mask.weight d g *
              (toState ((A g).output u)).conditionalEntropy) + 360*n := by
  obtain ⟨L,first,expand⟩ := Expander.exists_expander (b+b) (by omega)
  obtain ⟨w,small⟩ := small_unions b (by omega) L
  have count : Fintype.card Site = 60 := by simp [Site]
  have bound (S) : Mask.nullity (widths b) (physical L w) S ≤ 240 :=
    (small S).le.trans (by decide)
  refine ⟨L,w,first,expand,individual L w,small,fun n => ?_⟩
  exact ⟨Mask.all_ports _ _ count bound n,Mask.commutant_bound _ _ count bound n⟩

end Noncomputability.Graph
end

/- Noncomputability.MaskedControls -/
section
/-!
# Control entropy from ordinary mask outputs

The hypothesis on every decomposition is an average of branch
conditional entropies in bits. No input correlation estimate or
classical measurement law is assumed.
-/
namespace Noncomputability.Control
open Graph Sharing RandomPair
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4000

set_option maxHeartbeats 1000000 in
theorem masked_controls {r n b : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    (e : Mask.Label d ≃+ Survival.Label b 1)
    (hc : Fintype.card Ω = 60*n) (small : ∀ S, Mask.nullity d e S ≤ 240*n)
    (ψ : Word b × Extra r n P → Past r n → ℂ)
    (unit : ∑ f, ∑ t, Complex.normSq (ψ f t) = 1)
    (L : Fin 5 → Change (Word r)) (w : Fin 56 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (x z : Fin n → Bool) (Γ : ℝ)
    (means : ∀ a, allCuts (P := P) L w (settings x z a)
      (fun s => MeanCut d e (rotated ψ a) s Γ)) :
    ∀ a, 3 * (r : ℝ) * n - bits (born ψ a) ≤ 12714 * (2*Γ + 360*n) := by
  refine quantum_controls ψ unit L w first expand x z (2*Γ + 360*n) ?_
  intro a
  obtain ⟨X,XZ,XYZ,graphs⟩ := means a
  exact ⟨mean_cut d e _ _ Γ n hc small X, mean_cut d e _ _ Γ n hc small XZ,
    mean_cut d e _ _ Γ n hc small XYZ, fun s => mean_cut d e _ _ Γ n hc small (graphs s)⟩

set_option maxHeartbeats 1400000 in
theorem ordinary_controls (b : ℕ) (hb : 8 ≤ b) :
    ∃ (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)),
      L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
      (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
      ∀ (n : ℕ) (P : Type) [Fintype P] [DecidableEq P]
        (ψ : Word (total b*n) × Extra (b+b) n P → Past (b+b) n → ℂ),
      (∑ f, ∑ t, Complex.normSq (ψ f t) = 1) →
      ∀ (x z : Fin n → Bool) (Γ : ℝ),
      (∀ a, allCuts (P := P) L w (settings x z a)
        (fun s => MeanCut (Mask.portWidths (widths b) n)
          (Mask.flatEquiv (widths b) (physical L w) n) (rotated ψ a) s Γ)) →
      ∀ a, 3 * ((b+b : ℕ) : ℝ) * n - bits (born ψ a) ≤ 12714 * (2*Γ + 360*n) := by
  obtain ⟨L,w,first,expand,_,small,_⟩ := graph_masks b hb
  refine ⟨L,w,first,expand,small,?_⟩
  intro n P fP dP ψ unit x z Γ means
  have hc : Fintype.card (Fin n × Site) = 60*n := by
    rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card Site = 60 by simp [Site], Nat.mul_comm]
  have bound (S) : Mask.nullity (widths b) (physical L w) S ≤ 240 :=
    (small S).le.trans (by decide)
  exact masked_controls _ _ hc (Mask.flat_small _ _ bound n)
    ψ unit L w first expand x z Γ means

end Noncomputability.Control
end

/- Noncomputability.ExcessControls -/
section
/-!
# Control deficit in terms of the joint excess

For a physical realization of the ten cuts the sole input-dependent
cost is the excess of the two masks. The proof first bounds each
conditional entropy by the same fair mean, then uses equation (3).
-/
namespace Noncomputability.Control
open Sharing RealPauli RandomPair
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

set_option maxHeartbeats 1800000 in
theorem excess_controls {r n b : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    (e : Mask.Label d ≃+ Survival.Label b 1)
    (hc : Fintype.card Ω = 60*n) (small : ∀ S, Mask.nullity d e S ≤ 240*n)
    (U V : Mask.Dual d → unitary (Register b 1))
    (hU : Mask.ActsBySigns d e U) (hV : Mask.ActsBySigns d e V)
    (ρ : QIT.State (Mask.PairRows b 1)) (ψ : Word b × Extra r n P → Past r n → ℂ)
    (unit : ∑ f, ∑ t, Complex.normSq (ψ f t) = 1)
    (L : Fin 5 → Change (Word r)) (w : Fin 56 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (x z : Fin n → Bool)
    (factors : ∀ a, allCuts (P := P) L w (settings x z a)
      (fun s => Realized d e U V ρ (rotated ψ a) s)) :
    let G := Mask.pairedExcess d U V ρ;
    -300 * (n : ℝ) ≤ G ∧
    ∀ a, 3 * (r : ℝ) * n - bits (born ψ a) ≤ 101712 * (G + 345*n) := by
  let G := Mask.pairedExcess d U V ρ
  refine ⟨(Mask.paired_bounds d e n hc small U V hU hV ρ).1, ?_⟩
  have means (a) : allCuts (P := P) L w (settings x z a)
      (fun s => MeanCut d e (rotated ψ a) s (4 * G + 1200*n)) := by
    obtain ⟨X,XZ,XYZ,H⟩ := factors a
    exact ⟨realized_mean d e U V ρ _ _ n hc small hU hV X,
      realized_mean d e U V ρ _ _ n hc small hU hV XZ,
      realized_mean d e U V ρ _ _ n hc small hU hV XYZ,
      fun s => realized_mean d e U V ρ _ _ n hc small hU hV (H s)⟩
  intro a
  refine (masked_controls d e hc small ψ unit L w first expand x z _ means a).trans_eq ?_
  change 12714 * (2 * (4 * G + 1200*n) + 360*n) = 101712 * (G + 345*n)
  ring

end Noncomputability.Control
end

/- Noncomputability.BasisControls -/
section
/-!
# Ordinary control estimate with only input coordinate hypotheses

The graph layout is chosen before the port count. The branch
unitaries are chosen before the joint input. The lower bound on
the excess applies even without the control coordinate hypotheses.
-/
namespace Noncomputability.Control
open Nonadditivity Channels Entropy FlagEntropy RealPauli Sharing Graph RandomPair
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000 in
theorem basis_controls (b : ℕ) (hb : 8 ≤ b) :
    ∃ (L : Fin 5 → Change (Graph.V b)) (w : Fin 56 → Change (Graph.V b)),
      L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
      (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
      ∀ n : ℕ, let d := Mask.portWidths (widths b) n
               let e := Mask.flatEquiv (widths b) (physical L w) n
      ∃ U : Mask.Dual d → unitary (Register (total b*n) 1),
        Mask.ActsBySigns d e U ∧
        ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1),
        let G := Mask.pairedExcess d U U (toState (pureState v hv))
        (-300 * (n : ℝ) ≤ G) ∧
        ∀ (P : Type) [Fintype P] [DecidableEq P]
          (ψ : Word (total b*n) × Extra (b+b) n P → Past (b+b) n → ℂ),
        (∑ f, ∑ t, Complex.normSq (ψ f t) = 1) →
        ∀ (x z : Fin n → Bool),
        (∀ a, allCuts (P := P) L w (settings x z a)
          (fun s => BasisCut d e v (rotated ψ a) s)) →
        ∀ a, 3 * ((b+b : ℕ) : ℝ) * n - bits (born ψ a) ≤ 101712 * (G + 345*n) := by
  obtain ⟨L,w,first,expand,_,small,_⟩ := graph_masks b hb
  refine ⟨L,w,first,expand,small,?_⟩
  intro n
  let d := Mask.portWidths (widths b) n
  let e := Mask.flatEquiv (widths b) (physical L w) n
  have hc : Fintype.card (Fin n × Site) = 60*n := by
    rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card Site = 60 by simp [Site], Nat.mul_comm]
  have bound (S) : Mask.nullity (widths b) (physical L w) S ≤ 240 :=
    (small S).le.trans (by decide)
  have flat := Mask.flat_small _ _ bound n
  obtain ⟨U,hU⟩ := Mask.displacements d e
  refine ⟨U,hU,?_⟩
  intro v hv
  let ρ := toState (pureState v hv)
  refine ⟨(Mask.paired_bounds d e n hc flat U U hU hU ρ).1,?_⟩
  intro P fP dP ψ unit x z maps
  have cuts (a) : allCuts (P := P) L w (settings x z a)
      (fun s => Realized d e U U ρ (rotated ψ a) s) := by
    obtain ⟨X,XZ,XYZ,H⟩ := maps a
    have one := rotated_mass ψ unit a
    exact ⟨basis_realized d e U U hU hU v hv _ one _ X,
      basis_realized d e U U hU hU v hv _ one _ XZ,
      basis_realized d e U U hU hU v hv _ one _ XYZ,
      fun s => basis_realized d e U U hU hU v hv _ one _ (H s)⟩
  exact (excess_controls d e hc flat U U hU hU ρ ψ unit L w first expand x z cuts).2

end Noncomputability.Control
end

/- Noncomputability.PhysicalControls -/
section
/-!
# The ordinary masks force high measured control entropy
The choice of layout precedes n and the choice of implementation
precedes the joint input. There are no hypotheses about the measured
laws, entropy, tensor cuts, or the action of the graph on the input.
-/

namespace Noncomputability.Control
open Nonadditivity Channels Entropy FlagEntropy Graph Sharing RandomPair RealPauli
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000 in
theorem physical_controls (b : ℕ) (hb : 8 ≤ b) :
    ∃ (L : Fin 5 → Change (Graph.V b)) (w : Fin 56 → Change (Graph.V b)),
      L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
      (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
      ∀ n : ℕ, let d := Mask.portWidths (widths b) n
               let e := Mask.flatEquiv (widths b) (physical L w) n
      ∃ U : Mask.Dual d → unitary (Register (Graph.total b*n) 1),
        Mask.ActsBySigns d e U ∧
        ∀ (v : Mask.PairRows (Graph.total b*n) 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1),
        let G := Mask.pairedExcess d U U (toState (pureState v hv))
        (-300 * (n : ℝ) ≤ G) ∧
        ∀ x z a : Fin n → Bool,
          3 * ((b+b : ℕ) : ℝ) * n - bits (born (portInput x z v) a) ≤ 101712 * (G + 345*n) := by
  obtain ⟨L,w,first,expand,small,est⟩ := basis_controls b hb
  refine ⟨L,w,first,expand,small,?_⟩
  intro n
  obtain ⟨U,act,bound⟩ := est n
  refine ⟨U,act,?_⟩
  intro v hv
  obtain ⟨lower,upper⟩ := bound v hv
  refine ⟨lower,?_⟩
  intro x z a
  exact upper (BlockWord b n) (portInput x z v) (portInput_unit x z v hv)
    x z (port_cuts L w x z v) a

end Noncomputability.Control
end

/- Noncomputability.OrdinaryDeficit -/
section
/-! # Ordinary excess controls the full marginal deficit

Every displacement realization works, so the same bound can be used
for tensor implementations of a single-port mask. All averages are on
one input vector. Neither the ports nor the two sides need be independent.
-/
namespace Noncomputability.Graph
open Nonadditivity Channels FlagEntropy RealPauli Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

theorem fixed_deficit {b : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (first : L 0 = LinearEquiv.refl _ _)
    (expand : Expander.Expands L) (small : ∀ S, Mask.nullity (widths b) (physical L w) S ≤ 240)
    (n : ℕ) :
    let d := Mask.portWidths (widths b) n
    let e := Mask.flatEquiv (widths b) (physical L w) n
    ∀ U : Mask.Dual d → unitary (Register (total b*n) 1), Mask.ActsBySigns d e U →
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1),
      let ρ := toState (pureState v hv)
      let G := Mask.pairedExcess d U U ρ
      let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
      (-300 * (n : ℝ) ≤ G) ∧ Δ ≤ 17090328 * (G + 345*n) := by
  intro d e U act v hv ρ G Δ
  have hc : Fintype.card (Fin n × Site) = 60*n := by
    rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card Site = 60 by simp [Site], Nat.mul_comm]
  have flat := Mask.flat_small _ _ small n
  refine ⟨(Mask.paired_bounds d e n hc flat U U act act ρ).1, ?_⟩
  let C := controlsSites n univ
  let H (i : Fin 56) := helperSites (fun _ : Fin n => i)
  let P := payloadSites n
  let f := Masks.gain U (Purity.density ρ.marginalA)
  have measured (i : Fin 56) :
      f ⊤ - f (phaseMoves e (helperIndex i).1 ⊔ Mask.forget d C) ≤ 101712 * (G + 345*n) := by
    let s := (helperIndex i).1
    let x := fun _ : Fin n => s 0
    let z := fun _ : Fin n => s 2
    let ψ := portInput x z v
    have unit := portInput_unit x z v hv
    have realized (a) : allCuts (P := Control.BlockWord b n) L w (settings x z a)
        (fun t => Realized d e U U ρ (rotated ψ a) t) := by
      obtain ⟨X,XZ,XYZ,F⟩ := port_cuts L w x z v a
      have one := rotated_mass ψ unit a
      exact ⟨basis_realized d e U U act act v hv _ one _ X,
        basis_realized d e U U act act v hv _ one _ XZ,
        basis_realized d e U U act act v hv _ one _ XYZ,
        fun r => basis_realized d e U U act act v hv _ one _ (F r)⟩
    exact (measured_gain L w U act s v hv).trans_le
      ((excess_controls d e hc flat U U act act ρ ψ unit L w first expand x z realized).2
        (fun _ => s 1))
  have cost := site_gain d e n hc flat U act v hv
  have bound := Masks.twirl_chain U (Mask.signs_projective d e U act)
    (Purity.density ρ.marginalA) (Mask.moves d e C) (Mask.forget d C)
    (Mask.moves d e P) (Mask.forget d P) (fun i => Mask.moves d e (H i))
    (fun i => Mask.forget d (H i)) (fun i => phaseMoves e (helperIndex i).1)
    (phases_inside L w) (graph_join L w n) (controls_join L w n)
    (payload_join L w n) (layout_span L w n) (8 * (G + 345*n)) (101712 * (G + 345*n))
    (cost C (control_factor L w n)) (cost P (payload_factor L w n))
    (fun i => cost (H i) (graph_factor L w n i)) measured
  have full : f ⊤ = Δ := by
    simpa only [Nat.mul_one] using Mask.total_gain d e U act ρ.marginalA
  exact full.symm.trans_le (bound.trans_eq (by ring))

theorem ordinary_deficit (b : ℕ) (hb : 8 ≤ b) :
    ∃ (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b)),
      L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
      (∀ i, Mask.nullity (widths b) (physical L w) {i} = 0) ∧
      (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
      ∀ n : ℕ, let d := Mask.portWidths (widths b) n
               let e := Mask.flatEquiv (widths b) (physical L w) n
      ∃ U : Mask.Dual d → unitary (Register (total b*n) 1),
        Mask.ActsBySigns d e U ∧
        ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1),
        let ρ := toState (pureState v hv)
        let G := Mask.pairedExcess d U U ρ
        let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
        (-300 * (n : ℝ) ≤ G) ∧ Δ ≤ 17090328 * (G + 345*n) := by
  obtain ⟨L,w,first,expand,one,small,_⟩ := graph_masks b hb
  refine ⟨L,w,first,expand,one,small,?_⟩
  intro n
  obtain ⟨U,act⟩ := Mask.displacements (Mask.portWidths (widths b) n)
    (Mask.flatEquiv (widths b) (physical L w) n)
  exact ⟨U,act,fixed_deficit L w first expand (fun S => (small S).le.trans (by decide)) n U act⟩

end Noncomputability.Graph
end

/- Noncomputability.EffectiveSwitch -/
section
/-! # From one computable description to the switched bounds at every length -/
namespace Noncomputability.Layout
open Nonadditivity Channels FlagEntropy Graph Sharing RealPauli
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem Ports.bounds {b : ℕ} (C : Ports b) (p : ℝ) (hp : 0 ≤ p)
    (small : p ≤ 1 / (20*(1+17090328))) (valid : C.Valid p) : C.Bounds p := by
  have hp1 : p ≤ 1 := small.trans (by norm_num)
  have count : Fintype.card Site = 60 := by simp [Site]
  have nulls := fun S => (valid.small S).le.trans (by decide : 162 ≤ 240)
  intro n d e
  have flat := Mask.flat_small (widths b) (physical C.control C.helper) nulls n
  obtain ⟨A,hA,_,hP,hQ⟩ :=
    Mask.port_implementation (widths b) n (physical C.control C.helper) C.U valid.signs
  refine ⟨A,hA,?_,?_,?_,?_,?_⟩
  · exact Mask.block_action (widths b) C.fair C.P C.U (Mask.forget (widths b)) valid.mapP n
      Mask.portSet _ (Mask.forget d) A (Mask.portSet_bijective n) (Mask.fair_law C.fair valid.probP n) hP
  · refine Mask.block_action (widths b) C.ordinary C.Q C.U (Mask.erase (widths b)) valid.mapQ n
      (Mask.flagEquiv (widths b) n).symm _ (Mask.erase d) A (Equiv.bijective _) ?_ ?_
    · intro g
      obtain ⟨u,rfl⟩ := (Mask.flagEquiv (widths b) n).surjective g
      simp only [Equiv.symm_apply_apply, valid.probQ]
      exact Mask.port_weight (widths b) n u
    · intro g
      obtain ⟨u,rfl⟩ := (Mask.flagEquiv (widths b) n).surjective g
      exact hQ u
  · exact Mask.switched_action (widths b) n C.U C.R C.T valid.mapT A hQ p C.switched valid.probT
  · simpa only [Nat.mul_one,Ports.OutputBounds] using Mask.switched_both (widths b) n p hp hp1 C.R e A hA count flat (C.branch n)
      (Mask.switched_branch (widths b) n C.U C.R C.T valid.mapT A hQ)
  · intro v hv ρ Δ G H f K
    obtain ⟨low,high⟩ :=
      fixed_deficit C.control C.helper valid.first valid.expand nulls n A hA v hv
    have comp : (1-2*p)*G - 3*p*Δ/2 - 60*p*n ≤ H :=
      by simpa only [Nat.mul_one] using Mask.pure_switch (widths b) n p hp hp1 C.R e A hA count v hv
    obtain ⟨stable,deficit⟩ := Mask.switch_stable (N := (n : ℝ)) (C := 17090328)
      (by positivity) (by norm_num) hp small low high comp
    obtain ⟨bot,top,slack⟩ := Mask.switch_slack (widths b) n p hp hp1 C.R e A hA count flat v hv
    simp only [Nat.mul_one] at bot top slack
    refine ⟨low,high,comp,stable,deficit,bot,top,slack,fun w => ?_⟩
    refine le_trans ?_ (Mask.upgrade_mean (widths b) n p hp hp1 C.R e A hA ρ w)
    rw [sub_eq_add_neg, ← mul_neg]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left top (by norm_num))

/-- The size, switch probability, layout code and all three Choi tables
are fixed before the blocklength or input state is chosen. -/
theorem effective_switch {α : Type} [Primcodable α] {b : α → ℕ} (hb : Primrec b)
    (p : α → Fraction) (hp : Primrec p) (range : ∀ t, (p t).val ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (k : α → ℕ) (s₁ s₂ s₃ : α → MatrixCode),
      Primrec k ∧ Primrec s₁ ∧ Primrec s₂ ∧ Primrec s₃ ∧
      ∀ t, 8 ≤ b t → ∃ C : Ports (b t), C.Valid (p t).val ∧
        C.DescribedBy (k t) (s₁ t) (s₂ t) (s₃ t) ∧
        ((p t).val ≤ 1 / (20*(1+17090328)) → C.Bounds (p t).val) := by
  obtain ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,h⟩ := switch_channels hb p hp range
  refine ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,fun t ht => ?_⟩
  obtain ⟨C,valid,desc⟩ := h t ht
  exact ⟨C,valid,desc,fun small => C.bounds _ (range t).1 small valid⟩

end Noncomputability.Layout
end

/- Noncomputability.TripleNoise -/
section
/-! # The common labels of three displacement masks -/
namespace Noncomputability.Mask

variable {Ω : Type} (d : Ω → ℕ)

/-- A sum of character groups annihilates the intersection of the two
corresponding subspaces, and contains every character that does so. -/
private theorem join_annihilators
    (F : Dual d ≃+ Module.Dual (ZMod 2) (Label d))
    {H K : AddSubgroup (Dual d)} {V W : Submodule (ZMod 2) (Label d)}
    (h : ∀ φ, φ ∈ H ↔ F φ ∈ V.dualAnnihilator)
    (k : ∀ φ, φ ∈ K ↔ F φ ∈ W.dualAnnihilator) (φ : Dual d) :
    φ ∈ H ⊔ K ↔ F φ ∈ (V ⊓ W).dualAnnihilator := by
  rw [Subspace.dualAnnihilator_inf_eq, AddSubgroup.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, (h a).mp ha, _, (k b).mp hb, (map_add F a b).symm⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨a, rfl⟩ := F.surjective u
    obtain ⟨b, rfl⟩ := F.surjective v
    exact ⟨_, (h a).mpr hu, _, (k b).mpr hv, F.injective ((map_add F a b).trans huv)⟩

/-- The joint noise group of three masks is precisely the annihilator of
the labels retained at every site by all three flags. -/
theorem triple_erase [Fintype Ω] (R : Fin 3 → Flag d) (φ : Dual d) :
    φ ∈ erase d (R 0) ⊔ erase d (R 1) ⊔ erase d (R 2) ↔
      ∀ x : Label d, (∀ t i, x i ∈ retained (R t i)) → φ x = 0 := by
  let F : Dual d ≃+ Module.Dual (ZMod 2) (Label d) := AddMonoidHom.toZModLinearMapEquiv 2
  let V (t : Fin 3) : Submodule (ZMod 2) (Label d) :=
    Submodule.pi Set.univ fun i => retained (R t i)
  have one (t : Fin 3) (ψ : Dual d) :
      ψ ∈ erase d (R t) ↔ F ψ ∈ (V t).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    change (∀ x, keep d (R t) x = true → ψ x = 0) ↔ ∀ x ∈ V t, ψ x = 0
    simp [keep, V]
  rw [join_annihilators d F (join_annihilators d F (one 0) (one 1)) (one 2),
    Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx
    exact h x ⟨⟨fun i _ => hx 0 i, fun i _ => hx 1 i⟩, fun i _ => hx 2 i⟩
  · intro h x hx
    apply h x
    intro t i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) t with rfl | rfl | rfl
    · exact hx.1.1 i trivial
    · exact hx.1.2 i trivial
    · exact hx.2 i trivial

end Noncomputability.Mask

namespace Noncomputability.Graph

/-- The three switches leave only the shifts of the payload in common. -/
theorem triple_noise {b : ℕ} (R : Fin 3 → Mask.Flag (widths b))
    (hR : ∀ t i, Mask.retained (R t i) = switch b t i) (φ : Mask.Dual (widths b)) :
    φ ∈ Mask.erase (widths b) (R 0) ⊔ Mask.erase (widths b) (R 1) ⊔
      Mask.erase (widths b) (R 2) ↔
      ∀ x : Mask.Label (widths b), (∀ i : Fin 3 ⊕ Fin 56, x (.inl i) = 0) →
        (x (.inr ())).2 = 0 → φ x = 0 := by
  rw [Mask.triple_erase]
  simp only [hR]
  constructor
  · intro h x old payload
    apply h x
    rintro t (i | ⟨⟩)
    · rw [old]
      exact Submodule.zero_mem _
    · exact (switch_payload t _).mpr payload
  · intro h x hx
    exact h x (fun i => switch_joint i (fun t => hx t (.inl i)))
      ((switch_payload 0 _).mp (hx 0 (.inr ())))

end Noncomputability.Graph
end

/- Noncomputability.EffectiveCycle -/
section
/-! # Simultaneous cycling for the computed channel and every input ensemble -/
namespace Noncomputability.Layout
open Nonadditivity Graph Sharing RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)

include valid in
theorem Ports.joined {n : ℕ} (g : Mask.Flag (Mask.portWidths (widths b) n))
    (S : Finset (Fin n)) (f : Fin n → Mask.Dual (widths b)) :
    Mask.portSum (widths b) n f ∈ Mask.joinedNoise (widths b) n C.R g S ↔
      ∀ j, if j ∈ S then ∀ v, f j (payload (v,0)) = 0
        else f j ∈ Mask.erase (widths b) ((Mask.flagEquiv (widths b) n).symm g j) := by
  rw [Mask.joinedNoise, Mask.mem_bundle]
  refine forall_congr' fun j => ?_
  by_cases hj : j ∈ S
  · simp only [Switching.patch, hj, if_true, Mask.triple_erase, valid.retained]
    change (∀ x, (∀ t, Retained t x) → f j x = 0) ↔ _
    simp only [switch_common]
    exact ⟨fun h v => h _ ⟨v,rfl⟩, by rintro h _ ⟨v,rfl⟩; exact h v⟩
  · simp only [Switching.patch, hj, if_false]

include valid in
theorem Ports.information (hp : 0 ≤ p) (hp1 : p ≤ 1) : C.Information p := by
  have count : Fintype.card Site = 60 := by simp [Site]
  have nulls := fun S => (valid.small S).le.trans (by decide : 162 ≤ 240)
  intro n d e
  have flat := Mask.flat_small (widths b) (physical C.control C.helper) nulls n
  obtain ⟨A,hA,tensor,_,hQ⟩ :=
    Mask.port_implementation (widths b) n (physical C.control C.helper) C.U valid.signs
  have same (ρ) : Mask.switchEntropy (widths b) n p C.R A ρ = C.meanOutput n ρ := by
    unfold Ports.meanOutput
    simp only [valid.probT]
    exact Mask.switch_output_entropy (widths b) n p C.R A (C.branch n)
      (Mask.switched_branch (widths b) n C.U C.R C.T valid.mapT A hQ) ρ
  refine ⟨A,hA,tensor,same,C.joined p valid,?_⟩
  intro ι _ _ E
  have one := Mask.switch_information (widths b) n p hp hp1 C.R e A hA count flat E
  have three := Mask.cycle_information (widths b) n p hp hp1 C.R e A hA count flat E
  simpa only [Nat.mul_one,same] using And.intro one three

/-- A single primitive recursive family works for the full range of
switch probabilities. Only the stability claim needs a small probability. -/
theorem effective_cycle {α : Type} [Primcodable α] {b : α → ℕ} (hb : Primrec b)
    (p : α → Fraction) (hp : Primrec p) (range : ∀ t, (p t).val ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (k : α → ℕ) (s₁ s₂ s₃ : α → MatrixCode),
      Primrec k ∧ Primrec s₁ ∧ Primrec s₂ ∧ Primrec s₃ ∧
      ∀ t, 8 ≤ b t → ∃ C : Ports (b t), C.Valid (p t).val ∧
        C.DescribedBy (k t) (s₁ t) (s₂ t) (s₃ t) ∧ C.Information (p t).val ∧
        ((p t).val ≤ 1 / (20*(1+17090328)) → C.Bounds (p t).val) := by
  obtain ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,h⟩ := effective_switch hb p hp range
  refine ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,fun t ht => ?_⟩
  obtain ⟨C,v,desc,bounds⟩ := h t ht
  exact ⟨C,v,desc,C.information _ v (range t).1 (range t).2,bounds⟩

end Noncomputability.Layout
end

/- Noncomputability.ActionEntropy -/
section
/-! # The switched output entropy is determined by the Pauli signs -/

namespace Noncomputability.Mask
open ReferencePurity RealPauli

/-- Two implementations with the same signs have identical conditional
outputs even in the presence of a reference system. -/
theorem erase_twirl_eq {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U V : Dual d → unitary (Register b m))
    (hu : ActsBySigns d e U) (hv : ActsBySigns d e V)
    {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Survival.Rows b m))
    (g : Flag d) : twirlState U (erase d g) ρ = twirlState V (erase d g) ρ := by
  have action (A : Dual d → unitary (Register b m)) (ha : ActsBySigns d e A) :=
    twirl_action (fun x => W (e x)) ρ A (erase d) (keep d) (fun φ x => sign (φ x))
      (fun φ ψ x => sign_add (φ x) (ψ x)) ha (keep_iff d)
  exact coeff_ext (fun x => W (e x)) (pauli_basis d e) _ _
    (fun x => (action U hu g x).trans (action V hv g x).symm)

end Noncomputability.Mask

namespace Noncomputability.Layout.Ports
open Graph RealPauli Control Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- Any realization of the prescribed signs gives the mean entropy of
the same public branches of the computed channel. -/
theorem action_entropy {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A)
    (ρ : QIT.State (PortWord b n)) :
    Mask.switchEntropy (widths b) n p C.R A ρ = C.meanOutput n ρ := by
  obtain ⟨V,hv,_,same,_⟩ := C.information p valid hp hp1 n
  rw [← same ρ]
  unfold Mask.switchEntropy Mask.switchMean
  refine sum_congr rfl fun u _ => ?_
  dsimp only
  rw [Mask.erase_twirl_eq _ _ A V act hv]

end Noncomputability.Layout.Ports
end

/- Noncomputability.FlaggedNoiseModel -/
section
/-! # Publicly flagged displacement averages on matrix blocks -/
noncomputable section
namespace Noncomputability.ReferencePurity

variable {B G F : Type} [Fintype B] [DecidableEq B] [AddGroup G] [Fintype G]
  [Fintype F] [DecidableEq F]

/-- Keep the sampled flag in the first output register. The input
matrix may be an off-diagonal block of a joint state. -/
def flaggedNoise (U : G → unitary (Matrix B B ℂ)) (H : F → AddSubgroup G) (p : F → ℝ) :
    Matrix B B ℂ →ₗ[ℂ] Matrix (F × B) (F × B) ℂ where
  toFun X := Matrix.of fun x y => if x.1 = y.1 then (p x.1 : ℂ) * noiseMap U (H x.1) X x.2 y.2 else 0
  map_add' X Y := by
    ext ⟨f,b⟩ ⟨g,c⟩ : 1
    by_cases h : f = g <;> simp [h, mul_add]
  map_smul' a X := by
    ext ⟨f,b⟩ ⟨g,c⟩ : 1
    by_cases h : f = g <;> simp [h, mul_left_comm]

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.FlaggedNoise -/
section
/-! # Entropy of displacement averages with public flags -/
namespace Noncomputability.ReferencePurity
open scoped NNReal

variable {B G F : Type} [Fintype B] [DecidableEq B] [AddGroup G] [Fintype G]
  [Fintype F] [DecidableEq F]
  (U : G → unitary (Matrix B B ℂ)) (H : F → AddSubgroup G) (p : F → ℝ)

/-- The public flag contributes its Shannon entropy. The formula holds
for every joint input, including entanglement with the reference. -/
theorem flagged_reference (pos : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1)
    {R : Type} [Fintype R] [DecidableEq R] (ρ : QIT.State (R × B)) :
    ∃ σ : QIT.State (R × (F × B)),
      (∀ i j, block σ.matrix i j = flaggedNoise U H p (block ρ.matrix i j)) ∧
      σ.vonNeumann = -(∑ f, QIT.xlog2 (p f)) +
        ∑ f, p f * (twirlState U (H f) ρ).vonNeumann := by
  let E : QIT.Ensemble F (R × B) := {
    probs := fun f => ⟨p f, pos f⟩
    weights_sum := by
      apply NNReal.eq
      erw [NNReal.coe_sum, NNReal.coe_one]
      exact one
    states := fun f => twirlState U (H f) ρ }
  let e : F × (R × B) ≃ R × (F × B) :=
    ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨E.cqState.reindex e, ?_, ?_⟩
  · intro i j
    ext ⟨f,b⟩ ⟨g,c⟩ : 1
    change QIT.Classical.block E.cqState.matrix f g (i,b) (j,c) =
      if f = g then (p f : ℂ) * noiseMap U (H f) (block ρ.matrix i j) b c else 0
    by_cases h : f = g
    · subst g
      rw [QIT.Classical.cqState_block_self, if_pos rfl, ← noise_block U (H f) ρ i j]
      rfl
    · rw [QIT.Classical.cqState_block_ne E h, if_neg h]
      rfl
  · rw [QIT.State.vonNeumann_reindex]
    exact QIT.cqState_vonNeumann E

/-- The same formula with a trivial reference. -/
theorem flagged_state (pos : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1) (ρ : QIT.State B) :
    ∃ σ : QIT.State (F × B), σ.matrix = flaggedNoise U H p ρ.matrix ∧
      σ.vonNeumann = -(∑ f, QIT.xlog2 (p f)) +
        ∑ f, p f * (twirlState U (H f) (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann := by
  obtain ⟨σ, act, ent⟩ := flagged_reference U H p pos one
    (ρ.reindex (Equiv.uniqueProd B Unit).symm)
  refine ⟨σ.reindex (Equiv.uniqueProd (F × B) Unit), act () (), ?_⟩
  rw [QIT.State.vonNeumann_reindex]
  exact ent

end Noncomputability.ReferencePurity
end

/- Noncomputability.FlaggedProfile -/
section
/-! # First-side entropy profile with the second flag retained -/
namespace Noncomputability.ReferencePurity

variable {B G F : Type} [Fintype B] [DecidableEq B] [AddCommGroup G] [Fintype G]
  [Fintype F] [DecidableEq F]
  (U : G → unitary (Matrix B B ℂ)) (H : F → AddSubgroup G) (p : F → ℝ)

private theorem reference_blocks (ρ : QIT.State (B × B)) (σ : QIT.State (B × (F × B)))
    (act : ∀ i j, block σ.matrix i j = flaggedNoise U H p (block ρ.matrix i j))
    (f g : F) (b c : B) :
    block (σ.reindex (Equiv.prodComm _ _)).matrix (f,b) (g,c) =
      if f = g then (p f : ℂ) •
        block ((twirlState U (H f) ρ).reindex (Equiv.prodComm _ _)).matrix b c
      else 0 := by
  ext i j : 1
  change block σ.matrix i j (f,b) (g,c) = _
  rw [act]
  by_cases h : f = g
  · rw [if_pos h, Matrix.smul_apply, smul_eq_mul]
    change (if f = g then (p f : ℂ) * noiseMap U (H f) (block ρ.matrix i j) b c else 0) =
      (p f : ℂ) * block (twirlState U (H f) ρ).matrix i j b c
    rw [if_pos h, noise_block]
  · rw [if_neg h]
    exact if_neg h

/-- One flagged output works for all subsequent averages on the first
input. Exchanging their order leaves the public flag and its law fixed. -/
theorem flagged_profile (pos : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1)
    (ρ : QIT.State (B × B)) :
    ∃ Z : QIT.State ((F × B) × B),
      (∀ i j x y, block Z.matrix x y i j = flaggedNoise U H p (block ρ.matrix i j) x y) ∧
      ∀ K : AddSubgroup G, (twirlState U K Z).vonNeumann = -(∑ f, QIT.xlog2 (p f)) +
        ∑ f, p f * (twirlState U K
          ((twirlState U (H f) ρ).reindex (Equiv.prodComm _ _))).vonNeumann := by
  obtain ⟨σ, act, _⟩ := flagged_reference U H p pos one ρ
  refine ⟨σ.reindex (Equiv.prodComm _ _), ?_, ?_⟩
  · intro i j x y
    exact congrArg (fun M => M x y) (act i j)
  intro K
  let τ := (twirlState U K (ρ.reindex (Equiv.prodComm _ _))).reindex (Equiv.prodComm _ _)
  obtain ⟨σ', act', ent⟩ := flagged_reference U H p pos one τ
  have eq : twirlState U K (σ.reindex (Equiv.prodComm _ _)) =
      σ'.reindex (Equiv.prodComm _ _) := by
    apply QIT.State.ext
    ext ⟨⟨f,b⟩,i⟩ ⟨⟨g,c⟩,j⟩ : 1
    change block (twirlState U K (σ.reindex (Equiv.prodComm _ _))).matrix (f,b) (g,c) i j =
      block (σ'.reindex (Equiv.prodComm _ _)).matrix (f,b) (g,c) i j
    rw [noise_block, reference_blocks U H p ρ σ act, reference_blocks U H p τ σ' act']
    by_cases h : f = g
    · rw [if_pos h, if_pos h, map_smul, ← noise_block, swap_twirls_state]
    · rw [if_neg h, if_neg h, map_zero]
  rw [eq, QIT.State.vonNeumann_reindex, ent]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun f _ =>
    congrArg (p f * ·) (swap_twirls U U K (H f) ρ).symm)

end Noncomputability.ReferencePurity
end

/- Noncomputability.SwitchFlagLaw -/
section
/-! # Product law of the public switch flags -/

namespace Noncomputability.Mask

/-- Sampling all flags independently gives a probability law for each
blocklength, including the empty product. -/
theorem switch_law {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Nonempty (Fin n → SwitchFlag d) ∧
    (∀ u : Fin n → SwitchFlag d, 0 ≤ ∏ j, switchWeight d p (u j)) ∧
    (∑ u : Fin n → SwitchFlag d, ∏ j, switchWeight d p (u j)) = 1 := by
  refine ⟨⟨fun _ => ((false,0),fun _ => LinearEquiv.refl _ _)⟩, ?_, ?_⟩
  · exact fun u => Finset.prod_nonneg fun j _ => switchWeight_nonneg d p hp hp1 (u j)
  · simpa [switchWeight_sum] using (Fintype.prod_sum (fun _ : Fin n => switchWeight d p)).symm

end Noncomputability.Mask
end

/- Noncomputability.JointProfileReference -/
section
/-! # A common flagged state for the profile and the branch cost -/

namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- The switch flags and the second output form a common reference for all
masks. Removing the flag entropy gives the unadjusted masked entropy.
In the four-term difference both the flag entropy and width terms cancel. -/
theorem joint_profile_reference {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    {b m : ℕ} (A : Dual (portWidths d n) → unitary (Register b m))
    (ρ : QIT.State (PairRows b m)) :
    let D := portWidths d n
    let F := Fin n → SwitchFlag d
    let H := fun u : F => erase D (flagEquiv d n (choice d R ∘ u))
    let q := fun u : F => ∏ j, switchWeight d p (u j)
    ∃ Z : QIT.State ((F × Survival.Rows b m) × Survival.Rows b m),
      (∀ i j x y, block Z.matrix x y i j = flaggedNoise A H q (block ρ.matrix i j) x y) ∧
      (∀ U, (twirlState A (forget D U) Z).vonNeumann - (-(∑ u, QIT.xlog2 (q u))) =
        ∑ u : F, q u * (twirlState A (forget D U)
          (afterSecond D A ρ (flagEquiv d n (choice d R ∘ u)))).vonNeumann) ∧
      ∀ U V : Finset (Fin n × Ω), Disjoint U V →
        let N := fun S => twirlState A (forget D S) Z
        let f := switchProfile d n p R A ρ
        (N U).vonNeumann + (N V).vonNeumann - (N (U ∪ V)).vonNeumann - (N ∅).vonNeumann =
          f U + f V - f (U ∪ V) - f ∅ := by
  intro D F H q
  obtain ⟨_, pos, one⟩ := switch_law d p hp hp1 n
  obtain ⟨Z, act, ent⟩ := flagged_profile A H q pos one ρ
  refine ⟨Z, act, ?_, ?_⟩
  · intro U
    exact (congrArg (· - (-(∑ u, QIT.xlog2 (q u)))) (ent (forget D U))).trans
      (add_sub_cancel_left _ _)
  intro U V disj N f
  have eq (S) : (N S).vonNeumann = -(∑ u, QIT.xlog2 (q u)) +
      (f S + 2 * (width D univ : ℝ) - width D S) := by
    refine (ent (forget D S)).trans ?_
    have cancel (a x y z : ℝ) : a + x = a + ((x - y + z) + y - z) := by ring
    exact cancel _ _ (2 * (width D univ : ℝ)) (width D S)
  have add : width D (U ∪ V) = width D U + width D V := sum_union disj
  have zero : width D ∅ = 0 := sum_empty
  rw [eq, eq, eq, eq, add, zero, Nat.cast_add, Nat.cast_zero]
  ring

end Noncomputability.Mask
end

/- Noncomputability.ReportMap -/
section
/-! # Exactly which words each preassigned observation distinguishes -/
namespace Noncomputability.Switching
open Sharing Finset

variable {b n : ℕ} (t : Assignment b n)

theorem assigned_disjoint : Disjoint (assigned true t) (assigned false t) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have u := (mem_filter.mp hi).2.2.2
  have v := (mem_filter.mp hj).2.2.2
  exact Bool.noConfusion (u.symm.trans v)

private theorem cast_onto {b a d : ℕ} (f : Word b →+ Word a)
    (hd : a = d)
    (hf : Function.Surjective f) : Function.Surjective (withWidth f hd) := by
  subst d
  exact hf

private theorem cast_fibers {b a d : ℕ} (f : Word b →+ Word a)
    (hd : a = d) (x y : Word b) :
    withWidth f hd x = withWidth f hd y ↔ f x = f y := by
  subst d
  rfl

theorem report_surjective (i : Fin n) : Function.Surjective (reportMap t i) := by
  by_cases raw : i ∈ assigned true t
  · rw [reportMap, dif_pos raw]
    apply cast_onto
    · exact Function.surjective_id
  by_cases hashed : i ∈ assigned false t
  · rw [reportMap, dif_neg raw, dif_pos hashed]
    apply cast_onto
    · exact (t.2.2.2 i).map_onto
  · have zero : reportWidth t i = 0 := by simp [reportWidth,raw,hashed]
    haveI : Subsingleton (Word (reportWidth t i)) := by rw [zero]; infer_instance
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

theorem report_fibers (i : Fin n) (x y : Word b) :
    reportMap t i x = reportMap t i y ↔
      (i ∈ assigned true t → x = y) ∧ (i ∈ assigned false t →
        (t.2.2.2 i).map x = (t.2.2.2 i).map y) := by
  by_cases raw : i ∈ assigned true t
  · have hn := disjoint_left.mp (assigned_disjoint t) raw
    rw [reportMap, dif_pos raw, cast_fibers]
    simp [raw,hn]
  by_cases hashed : i ∈ assigned false t
  · rw [reportMap, dif_neg raw, dif_pos hashed, cast_fibers]
    simp [raw,hashed]
  · simp [reportMap, raw, hashed]

end Noncomputability.Switching
end

/- Noncomputability.ReportLift -/
section
/-! # Reporting a subarray of the provisionally empty ports -/

namespace Noncomputability.Layout
open Graph Sharing Switching Finset

/-- A port can be assigned a report only if none of its sites was
retained in the fair mask and it was not upgraded. -/
theorem provisional_disjoint {b n : ℕ} (t : Assignment b n) :
    Disjoint (t.1 ∪ (t.2.1 ×ˢ (univ : Finset Site)))
      ((assigned true t ∪ assigned false t) ×ˢ univ) := by
  refine disjoint_left.mpr ?_
  rintro ⟨i,j⟩ h he
  have empty (a : Bool) (ha : i ∈ assigned a t) : False := by
    obtain ⟨hu,hs,_⟩ := (mem_filter.mp ha).2
    exact (mem_union.mp h).elim (hs j) (fun h' => hu (mem_product.mp h').1)
  exact (mem_union.mp (mem_product.mp he).1).elim (empty true) (empty false)

/-- Represent every report by a word of the original width. The same array
works for all choices of activated ports. A report depends only on the
assigned coordinates, so any extension of the observed words gives it. -/
theorem report_lift {b n k m : ℕ} (t : Assignment b n)
    (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (hl : ∀ i, s (.inl i) ∈ assigned true t ∪ assigned false t)
    (hr : ∀ i, s (.inr i) ∉ assigned true t ∪ assigned false t) (J : Type) :
    ∃ a : Survival.Rows b k × J → Fin n → Word b,
      ∀ (S : Finset (Fin n)) (g : Survival.Rows b n → Survival.Rows b n),
      (∀ x y, g x = g y ↔ ∀ i ∈ S, (i ∈ assigned true t → x i = y i) ∧
        (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i))) →
      ∃ f : Survival.Rows b k × J → Survival.Rows b n,
        (∀ i j, f i = f j ↔ ∀ u ∈ S, a i u = a j u) ∧
        ∀ i x, i.1 = (fun j => x (s (.inl j))) → f i = g x := by
  have index (u : Fin n) :
      u ∈ assigned true t ∪ assigned false t ↔ ∃ j, s (.inl j) = u := by
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := s.surjective u
      cases j with
      | inl j => exact ⟨j,rfl⟩
      | inr j => exact (hr j h).elim
    · rintro ⟨j,rfl⟩
      exact hl j
  let fill (i : Survival.Rows b k × J) : Survival.Rows b n :=
    fun u => Sum.elim i.1 (fun _ => 0) (s.symm u)
  choose rep hrep using fun u y => report_surjective t u y
  have same (u : Fin n) (x y : Word b) :
      rep u (reportMap t u x) = rep u (reportMap t u y) ↔
      reportMap t u x = reportMap t u y := by
    constructor
    · intro h
      exact (hrep u _).symm.trans ((congrArg (reportMap t u) h).trans (hrep u _))
    · exact congrArg (rep u)
  refine ⟨fun i u => rep u (reportMap t u (fill i u)), fun S g hg =>
    ⟨fun i => g (fill i), ?_, ?_⟩⟩
  · intro i j
    simp only [hg, same, report_fibers]
  · intro i x hx
    refine (hg (fill i) x).mpr fun u _ => ?_
    have agree (h : u ∈ assigned true t ∪ assigned false t) : fill i u = x u := by
      obtain ⟨j,rfl⟩ := (index u).mp h
      simp [fill, hx]
    exact ⟨fun h => agree (mem_union_left _ h),
      fun h => congrArg (t.2.2.2 u).map (agree (mem_union_right _ h))⟩

end Noncomputability.Layout
end

/- Noncomputability.PortPartition -/
section
/-! # Enumerating the selected and unselected ports -/
namespace Noncomputability.Mask
open Finset

theorem port_partition {n : ℕ} (S : Finset (Fin n)) :
    ∃ s : (Fin S.card ⊕ Fin (n-S.card)) ≃ Fin n,
      (∀ i, s (.inl i) = (S.equivFin.symm i).val) ∧ (∀ i, s (.inr i) ∉ S) := by
  have card : Fintype.card {j : Fin n // j ∉ S} = n-S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let t := (Fintype.equivFinOfCardEq card).symm
  exact ⟨(S.equivFin.symm.sumCongr t).trans (Equiv.sumCompl (· ∈ S)),
    fun _ => rfl, fun i => (t i).property⟩

end Noncomputability.Mask
end

/- Noncomputability.JointReadout -/
section
/-! # Joint readout before discarding the spectator -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker

open scoped ComplexOrder

private theorem readout_slice {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
    (V : Matrix I I ℂ) (T : Matrix (I × X) (I × X) ℂ) (i j : I) (x y : X) :
    ((V ⊗ₖ (1 : Matrix X X ℂ)) * T * (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ) (i,x) (j,y) =
      (V * (Matrix.of fun a b => T (a,x) (b,y)) * Vᴴ) i j := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- Exchange the selected factor with an independent copy and rotate it.
The last formula keeps both spectator indices and both reference indices. -/
theorem joint_readout {A P I Q X : Type}
    [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
    (E : I ≃ A) (D : A × P ≃ X) (U : unitary (Matrix I I ℂ))
    (B : QIT.State A) (ρ : QIT.State (Q × X)) :
    let V := U.val ⊗ₖ (1 : Matrix Q Q ℂ)
    let L := V ⊗ₖ (1 : Matrix X X ℂ)
    ∃ (τ σ : QIT.State ((I × Q) × X)),
      (∃ e : (A × (Q × X)) ≃ ((I × Q) × X), τ = (B.prod ρ).reindex e) ∧
      (∀ i j x y a c p q, τ.matrix ((i,x),D (a,p)) ((j,y),D (c,q)) =
        B.matrix a c * ρ.matrix (x,D (E i,p)) (y,D (E j,q))) ∧
      σ.matrix = L * τ.matrix * Lᴴ ∧
      σ.marginalA.matrix = V * τ.marginalA.matrix * Vᴴ ∧
      σ.marginalBC = τ.marginalBC ∧
      (∀ i j x y a c p q, σ.matrix ((i,x),D (a,p)) ((j,y),D (c,q)) =
        B.matrix a c * (U.val * (Matrix.of fun r s =>
          ρ.matrix (x,D (E r,p)) (y,D (E s,q))) * U.valᴴ) i j) := by
  intro V L
  let e : (A × (Q × X)) ≃ ((I × Q) × X) :=
    { toFun := fun z => ((E.symm (D.symm z.2.2).1,z.2.1),D (z.1,(D.symm z.2.2).2))
      invFun := fun z => ((D.symm z.2).1,z.1.2,D (E z.1.1,(D.symm z.2).2))
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  let τ := (B.prod ρ).reindex e
  have raw (i j x y a c p q) : τ.matrix ((i,x),D (a,p)) ((j,y),D (c,q)) =
      B.matrix a c * ρ.matrix (x,D (E i,p)) (y,D (E j,q)) := by
    change B.matrix (D.symm (D (a,p))).1 (D.symm (D (c,q))).1 *
      ρ.matrix (x,D (E i,(D.symm (D (a,p))).2)) (y,D (E j,(D.symm (D (c,q))).2)) = _
    simp only [Equiv.symm_apply_apply]
  have unit : U.valᴴ * U.val = 1 := U.property.1
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unit, Matrix.one_mul, Matrix.one_kronecker_one]
  have hl : Lᴴ * L = 1 := by
    unfold L
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hv, Matrix.one_mul, Matrix.one_kronecker_one]
  let σ : QIT.State ((I × Q) × X) :=
    ⟨L * τ.matrix * Lᴴ, τ.pos.mul_mul_conjTranspose_same L, by
      rw [Matrix.trace_mul_cycle, hl, Matrix.one_mul, τ.trace_eq_one]⟩
  have rotated (i j : I) (x y : Q) (s t : X) :
      σ.matrix ((i,x),s) ((j,y),t) =
      (U.val * (Matrix.of fun a b => τ.matrix ((a,x),s) ((b,y),t)) * U.valᴴ) i j :=
    (readout_slice V τ.matrix (i,x) (j,y) s t).trans
      (readout_slice U.val (Matrix.of fun a b => τ.matrix (a,s) (b,t)) i j x y)
  refine ⟨τ,σ,⟨e,rfl⟩,raw,rfl,?_,?_,?_⟩
  · have tr : (∑ x : X, Matrix.of fun a b => τ.matrix (a,x) (b,x)) = τ.marginalA.matrix := by
      ext i j : 1
      rw [Matrix.sum_apply]
      rfl
    ext i j : 1
    change (∑ x : X, ((V ⊗ₖ (1 : Matrix X X ℂ)) * τ.matrix *
      (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ) (i,x) (j,x)) = _
    simp only [readout_slice, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, tr]
  · apply QIT.State.ext
    ext ⟨x,s⟩ ⟨y,t⟩ : 1
    let T := Matrix.of fun i j => τ.matrix ((i,x),s) ((j,y),t)
    change (∑ i, σ.matrix ((i,x),s) ((i,y),t)) = T.trace
    simp_rw [rotated]
    change (U.val * T * U.valᴴ).trace = _
    rw [Matrix.trace_mul_cycle, unit, Matrix.one_mul]
  · intro i j x y a c p q
    rw [rotated]
    let T := Matrix.of fun r s => ρ.matrix (x,D (E r,p)) (y,D (E s,q))
    have h : (Matrix.of fun r s => τ.matrix ((r,x),D (a,p)) ((s,y),D (c,q))) =
        B.matrix a c • T := Matrix.ext fun _ _ => raw _ _ _ _ _ _ _ _
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

end Noncomputability.Switching
end

/- Noncomputability.JointInformation -/
section
/-! # Conditional information and full entries of one readout state -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker

open scoped ComplexOrder

private theorem readout_entropy {A : Type} [Fintype A] [DecidableEq A] (ρ σ : QIT.State A)
    (V : Matrix A A ℂ) (hV : Vᴴ * V = 1) (hσ : σ.matrix = V * ρ.matrix * Vᴴ) :
    σ.vonNeumann = ρ.vonNeumann := by
  have hc : σ.matrix.charpoly = ρ.matrix.charpoly := by
    rw [hσ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have he : QIT.eigenvalueMultiset σ.pos.isHermitian =
      QIT.eigenvalueMultiset ρ.pos.isHermitian := by
    apply Multiset.map_injective (f := RCLike.ofReal (K := ℂ))
      (RCLike.ofReal_injective (K := ℂ))
    unfold QIT.eigenvalueMultiset
    rw [Multiset.map_map, Multiset.map_map, ← σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
      ← ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues, hc]
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset, he]

/-- Replacing either factor gives the two one-sided outputs. The same
state realizes the conditional information and the full readout blocks.
No assumption on the state of the reference is required. -/
theorem joint_information {A P I Q X : Type}
    [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
    (E : I ≃ A) (D : A × P ≃ X) (U : unitary (Matrix I I ℂ))
    (B : QIT.State A) (C : QIT.State P) (ρ L R : QIT.State (Q × X))
    (left : ∀ x y a c p q, L.matrix (x,D (a,p)) (y,D (c,q)) =
      B.matrix a c * ∑ z, ρ.matrix (x,D (z,p)) (y,D (z,q)))
    (right : ∀ x y a c p q, R.matrix (x,D (a,p)) (y,D (c,q)) =
      (∑ z, ρ.matrix (x,D (a,z)) (y,D (c,z))) * C.matrix p q) :
    let g := (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm X Q)).trans
      (Equiv.prodAssoc I Q X).symm
    ∃ ξ : QIT.State (I × (X × Q)),
      (ξ.reindex g).condMutualInfo = L.vonNeumann + R.vonNeumann - ρ.vonNeumann -
        (ρ.marginalA.vonNeumann + B.vonNeumann + C.vonNeumann) ∧
      (ξ.reindex g).marginalBC = L ∧
      ∀ i j x y a c p q, ξ.matrix (i,D (a,p),x) (j,D (c,q),y) =
        B.matrix a c * (U.val * (Matrix.of fun r s =>
          ρ.matrix (x,D (E r,p)) (y,D (E s,q))) * U.valᴴ) i j := by
  intro g
  let V := U.val ⊗ₖ (1 : Matrix Q Q ℂ)
  let W := V ⊗ₖ (1 : Matrix X X ℂ)
  obtain ⟨τ,σ,⟨e,he⟩,raw,full,aq,side,entries⟩ := joint_readout E D U B ρ
  have onSide : τ.marginalBC = L := by
    apply QIT.State.ext
    ext ⟨x,s⟩ ⟨y,t⟩ : 1
    obtain ⟨⟨a,p⟩,rfl⟩ := D.surjective s
    obtain ⟨⟨c,q⟩,rfl⟩ := D.surjective t
    change (∑ i, τ.matrix ((i,x),D (a,p)) ((i,y),D (c,q))) = _
    simp only [raw, left, ← mul_sum]
    exact congrArg (B.matrix a c * ·) (E.sum_comp fun z => ρ.matrix (x,D (z,p)) (y,D (z,q)))
  refine ⟨σ.reindex g.symm,?_,side.trans onSide,entries⟩
  change σ.condMutualInfo = _
  have traced (i j : I) (x y : Q) : τ.marginalA.matrix (i,x) (j,y) =
      ∑ p, ρ.matrix (x,D (E i,p)) (y,D (E j,p)) := by
    change (∑ s, τ.matrix ((i,x),s) ((j,y),s)) = _
    rw [← D.sum_comp (fun s => τ.matrix ((i,x),s) ((j,y),s)), Fintype.sum_prod_type]
    simp only [raw, ← mul_sum, ← sum_mul]
    rw [show (∑ a, B.matrix a a) = 1 from B.trace_eq_one, one_mul]
  have center (η : QIT.State ((I × Q) × X)) :
      η.marginalBOfABC = η.marginalBC.marginalA := by
    apply QIT.State.ext
    ext x y : 1
    exact Finset.sum_comm
  have middle : σ.marginalBOfABC = ρ.marginalA := by
    rw [center, side, ← center]
    apply QIT.State.ext
    ext x y : 1
    change (∑ i, τ.marginalA.matrix (i,x) (i,y)) = ∑ s, ρ.matrix (x,s) (y,s)
    rw [← D.sum_comp (fun s => ρ.matrix (x,s) (y,s)), Fintype.sum_prod_type]
    simp only [traced]
    exact E.sum_comp fun a => ∑ p, ρ.matrix (x,D (a,p)) (y,D (a,p))
  let d := ((Equiv.prodComm I Q).prodCongr (Equiv.refl P)).trans
    ((Equiv.prodAssoc Q I P).trans ((Equiv.refl Q).prodCongr
      ((E.prodCongr (Equiv.refl P)).trans D)))
  have other : R.reindex d.symm = τ.marginalA.prod C := by
    apply QIT.State.ext
    ext ⟨⟨i,x⟩,p⟩ ⟨⟨j,y⟩,q⟩ : 1
    change R.matrix (x,D (E i,p)) (y,D (E j,q)) = τ.marginalA.matrix (i,x) (j,y) * C.matrix p q
    rw [right, traced]
  have ent : R.vonNeumann = τ.marginalA.vonNeumann + C.vonNeumann := by
    rw [← QIT.State.vonNeumann_reindex R d.symm, other, QIT.State.vonNeumann_prod]
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul, Matrix.one_kronecker_one]
  have hw : Wᴴ * W = 1 := by
    unfold W
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hv, Matrix.one_mul, Matrix.one_kronecker_one]
  have all : τ.vonNeumann = B.vonNeumann + ρ.vonNeumann := by
    rw [he, QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_prod]
  rw [QIT.State.condMutualInfo_eq, QIT.State.marginalAB_eq_marginalA, middle, side, onSide,
    readout_entropy τ σ W hw full, readout_entropy τ.marginalA σ.marginalA V hv aq, ent, all]
  ring

end Noncomputability.Switching
end


