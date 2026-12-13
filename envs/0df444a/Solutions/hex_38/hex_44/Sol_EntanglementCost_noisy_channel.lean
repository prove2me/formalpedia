-- Prove2me | solution 1 for EntanglementCost.noisy_channel
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T17:33:25.738102+00:00
-- url     : https://prove2.me/submissions/09e7061f-3bba-4034-a4d8-3940c2bab6e9

import Definitions.hex_5f.hex_97.Def_ECProfiles
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- EntanglementCost.Noise -/
section
/-!
# A quadratic bound for the noisy readout

We use the tangent bound for log at the fourth root instead of Taylor's
theorem. This gives enough curvature on every ratio in (0,2].
-/

namespace EntanglementCost
open Real Set

theorem log_bend {r : ℝ} (hr : 0 < r) (h₂ : r ≤ 2) :
    log r + (r-1)^2 / 5 ≤ r-1 := by
  let u := √(√r)
  have hu : 0 < u := sqrt_pos.2 (sqrt_pos.2 hr)
  have hu₂ : u^2 = √r := sq_sqrt (sqrt_nonneg _)
  have hu₄ : u^4 = r := by rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, hu₂, sq_sqrt hr.le]
  have h₁ : u^2 ≤ 3/2 := by nlinarith only [hu₄, h₂, sq_nonneg (u^2-3/2)]
  have h₃ : u ≤ 5/4 := by nlinarith only [h₁, sq_nonneg (u-5/4)]
  have hb : (u^2+1)^2 ≤ 25/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 7/2 + u^2 by positivity)]
  have hx : (u+1)^2*(u^2+1)^2 ≤ 5*(u^2+2*u+3) := by
    nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (u+1)), h₃, h₁]
  have hlog := log_le_sub_one_of_pos hu
  rw [show log u = log r / 2 / 2 by
    rw [show u = √(√r) from rfl, log_sqrt (sqrt_nonneg _), log_sqrt hr.le]] at hlog
  have hsq : (r-1)^2 ≤ 5*(u^4-1-4*(u-1)) := by
    rw [← hu₄]
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (u-1))]
  linarith only [hsq, hu₄, hlog]

private theorem log_change {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2*x) :
    log y + ((y-x)/x)^2 / 5 ≤ log x + (y-x)/x := by
  have hm := log_bend (div_pos hy hx) ((div_le_iff₀ hx).mpr h)
  rw [log_div hy.ne' hx.ne'] at hm
  rw [sub_div, div_self hx.ne']
  linarith only [hm]

private theorem bend_pair {x y z δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < δ)
    (hx' : 0 < x+z) (hy' : 0 < y-z) (hl : -δ ≤ z) (hr : z ≤ δ)
    (h₁ : δ ≤ x) (h₂ : δ ≤ y) (hne : x ≤ 3*δ/2 ∨ y ≤ 3*δ/2) :
    log (x+z) + log (y-z) + 2/25 * (z/δ)^2 ≤ log x + log y + (1/x-1/y)*z := by
  have a := log_change hx hx' (by linarith only [h₁,hr])
  have b := log_change hy hy' (by linarith only [h₂,hl])
  rw [show x+z-x = z by ring] at a
  rw [show y-z-y = -z by ring, neg_div, neg_sq] at b
  have small (w : ℝ) (hw : 0 < w) (hw' : w ≤ 3*δ/2) :
      2/25 * (z/δ)^2 ≤ (z/w)^2 / 5 := by
    have h : 2*w^2 ≤ 5*δ^2 := by
      nlinarith only [sq_le_sq₀ hw.le (by positivity : 0 ≤ 3*δ/2) |>.mpr hw', sq_nonneg δ]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)]
  rw [show (1/x-1/y)*z = z/x - z/y by ring]
  rcases hne with h | h
  · linarith only [a, b, small x hx h, sq_nonneg (z/y)]
  · linarith only [a, b, small y hy h, sq_nonneg (z/x)]

private theorem log_spread {t ε : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : 0 < ε) :
    log (1/2+ε) + log (1-1/2+ε) - (log (t+ε) + log (1-t+ε)) ≤
      log (1+1/(4*ε)) := by
  have h₁ : 0 < t+ε := by linarith only [ht.1, he]
  have h₂ : 0 < 1-t+ε := by linarith only [ht.2, he]
  have h₃ : 0 < 1-1/2+ε := by linarith only [he]
  rw [← log_mul (by positivity) h₃.ne', ← log_mul h₁.ne' h₂.ne',
    ← log_div (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  apply (div_le_iff₀ (mul_pos h₁ h₂)).mpr
  have h : ε*(1+ε) ≤ (t+ε)*(1-t+ε) := by
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  field_simp
  nlinarith only [he]

/-- The analytic and probabilistic part of Theorem 8. The profile f
represents the cost before appending pure entanglement. The two conditional
probabilities t-δ and t+δ have mean t and the posterior is their mixture
with weights 1-s and s. -/
theorem noisy (f : ℝ → ℝ) (a b Δ : ℝ) (hΔ : 0 < Δ)
    (h : ContinuousOn f (Icc 0 1)) (hm : f (1/2) = (a+b-Δ)/2)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, max ((1-t)*a) (t*b) ≤ f t) :
    ∃ t δ x y : ℝ, 0 < δ ∧ 0 ≤ t-δ ∧ t+δ ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ y ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        let u := (1-s)*(t-δ) + s*(t+δ)
        Δ/(50*log (1+2*max a b/Δ)) * (2*s-1)^2 ≤
          (f u + (1-u)*x + u*y) - (f t + (1-t)*x + t*y) := by
  let A := max a b
  have ha : a ≤ A := le_max_left _ _
  have hb : b ≤ A := le_max_right _ _
  have half : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hA : 0 < A := by
    have hs := (max_le_iff.mp (hl _ half)).1
    linarith only [hm, hs, hΔ, hb]
  let ε := Δ/(8*A)
  let L := log (1+2*A/Δ)
  let κ := Δ/(4*L)
  have he : 0 < ε := by unfold ε; positivity
  have hL : 0 < L := log_pos (by
    have : 0 < 2*A/Δ := by positivity
    linarith only [this])
  have hk : 0 < κ := by unfold κ; positivity
  let w (t : ℝ) := log (t+ε) + log (1-t+ε)
  let g (t : ℝ) := f t - (1-t)*a - t*b + κ*w t
  have hc : ContinuousOn w (Icc 0 1) := by
    have h₁ : ContinuousOn (fun t : ℝ => t+ε) (Icc 0 1) :=
      continuousOn_id.add continuousOn_const
    have h₂ : ContinuousOn (fun t : ℝ => 1-t+ε) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).add continuousOn_const
    exact (h₁.log (fun t ht => ne_of_gt (by linarith only [he, ht.1]))).add
      (h₂.log (fun t ht => ne_of_gt (by linarith only [he, ht.2])))
  have hg : ContinuousOn g (Icc 0 1) :=
    ((h.sub ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).sub
      (continuousOn_id.mul continuousOn_const)).add (continuousOn_const.mul hc)
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,half⟩ hg
  let δ := min t (1-t)
  have hx : δ ≤ t := min_le_left _ _
  have hy : δ ≤ 1-t := min_le_right _ _
  have sep : Δ/4 ≤ (1-t)*a+t*b-f t := by
    have hw : w (1/2) - w t ≤ L := by
      have heq : 1/(4*ε) = 2*A/Δ := by unfold ε; field_simp; ring
      simpa only [w, heq, L] using log_spread ht he
    have hκ : κ * L = Δ/4 := by unfold κ; field_simp
    have hhalf : g t ≤ g (1/2) := hmin half
    unfold g at hhalf
    linarith only [hhalf, hm, hκ, mul_le_mul_of_nonneg_left hw hk.le]
  have near : 2*ε ≤ δ := by
    have hbnd : (1-t)*a+t*b-f t ≤ A*δ := by
      obtain ⟨p,q⟩ := max_le_iff.mp (hl t ht)
      rcases le_total t (1-t) with ht' | ht'
      · rw [show δ = t from min_eq_left ht']
        linarith only [p, mul_le_mul_of_nonneg_left hb ht.1]
      · rw [show δ = 1-t from min_eq_right ht']
        linarith only [q, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)]
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 8*A)]
    linarith only [sep, hbnd]
  have hd : 0 < δ := by linarith only [he, near]
  let d := a-b+κ*(1/(t+ε)-1/(1-t+ε))
  let x := max (-d) 0
  let y := max d 0
  have hdiff : y-x = d := by
    unfold y x
    rcases le_total d 0 with hd' | hd'
    · rw [max_eq_right hd', max_eq_left (neg_nonneg.mpr hd')]; ring
    · rw [max_eq_left hd', max_eq_right (neg_nonpos.mpr hd')]; ring
  refine ⟨t,δ,x,y,hd,sub_nonneg.mpr hx,by linarith only [hy],le_max_right _ _,
    le_max_right _ _,?_⟩
  intro s hs u
  let z := (2*s-1)*δ
  have hz : u = t+z := by unfold u z; ring
  have hlo : -δ ≤ z := by unfold z; linarith only [mul_nonneg hs.1 hd.le]
  have hhi : z ≤ δ := by unfold z; linarith only [mul_le_mul_of_nonneg_right hs.2 hd.le]
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hx,hlo,hz],by linarith only [hy,hhi,hz]⟩
  have small : t+ε ≤ 3*δ/2 ∨ 1-t+ε ≤ 3*δ/2 := by
    rcases min_choice t (1-t) with h' | h'
    · left; change δ = t at h'; linarith only [h', near]
    · right; change δ = 1-t at h'; linarith only [h', near]
  have hw := bend_pair (x := t+ε) (y := 1-t+ε) (z := z) (δ := δ)
    (by linarith only [ht.1,he]) (by linarith only [ht.2,he]) hd
    (by linarith only [hu.1,hz,he]) (by linarith only [hu.2,hz,he]) hlo hhi
    (by linarith only [he,hx]) (by linarith only [he,hy]) small
  rw [show t+ε+z = u+ε by linarith only [hz], show 1-t+ε-z = 1-u+ε by linarith only [hz],
    show z/δ = 2*s-1 from mul_div_cancel_right₀ _ hd.ne'] at hw
  have hscale : Δ/(50*log (1+2*max a b/Δ)) = κ*(2/25) := by
    change Δ/(50*L) = Δ/(4*L)*(2/25)
    ring
  rw [hscale]
  have hcomp : g t ≤ g u := hmin hu
  unfold g w at hcomp
  have hpad : (y-x)*z = d*z := congrArg (· * z) hdiff
  unfold d at hpad
  have hp : (1-u)*x+u*y-((1-t)*x+t*y) = (y-x)*z := by rw [hz]; ring
  linarith only [hcomp, hpad, hp, mul_le_mul_of_nonneg_left hw hk.le,
    congrArg (· * a) hz, congrArg (· * b) hz]

end EntanglementCost
end

/- EntanglementCost.Readings -/
section
/-! Noisy and successive readings of actual bipartite states, Theorems 8 and 9. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ProductState Real Set
open scoped Matrix

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

private theorem swapped (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    cost (joint ρ σ) = cost (joint σ ρ) := by
  rw [← add_zero (cost (joint σ ρ))]
  apply cost_shift
  intro w
  rw [pack_joint,pack_joint,add_comm (pack ρ),add_zero]

private theorem realize (ρ σ : PairState) :
    ∃ ω : BitState, cost ω.left = cost ρ.state ∧ cost ω.right = cost σ.state ∧
      profile ω.left ω.right (1/2) = (cost ρ.state + cost σ.state - saving ρ σ)/2 := by
  obtain ⟨r,hr,he⟩ := blank ρ.state
  obtain ⟨s,hs,hf⟩ := blank σ.state
  let ω : BitState := ⟨_,_,joint ρ.state s,joint r σ.state⟩
  have hp : pack (joint ω.left ω.right) =
      pack (joint (joint (joint ρ.state σ.state) r) s) := by
    change pack (joint (joint ρ.state s) (joint r σ.state)) = _
    simp only [pack_joint]
    ac_rfl
  have hc : cost (joint ω.left ω.right) = cost (joint (joint (joint ρ.state σ.state) r) s) + 0 :=
    cost_shift fun w => by rw [hp,add_zero]
  refine ⟨ω,?_,?_,?_⟩
  · change cost (joint ρ.state s) = _
    rw [padded_cost _ hs,hf,zero_div,add_zero]
  · change cost (joint r σ.state) = _
    rw [swapped,padded_cost _ hr,he,zero_div,add_zero]
  · rw [profile,flaggedAt_half,fair_identity,hc,padded_cost _ hs,padded_cost _ hr,he,hf,saving]
    ring

private theorem pad (ω : BitState) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ v : BitState, ∀ t ∈ Icc (0:ℝ) 1,
      profile v.left v.right t = profile ω.left ω.right t + (1-t)*x+t*y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max x y)
  obtain ⟨ψ,hψ,h₁⟩ := pure_qubits n x hx ((le_max_left _ _).trans hn.le)
  obtain ⟨χ,hχ,h₂⟩ := pure_qubits n y hy ((le_max_right _ _).trans hn.le)
  refine ⟨⟨_,_,joint ω.left ψ,joint ω.right χ⟩,?_⟩
  intro t ht
  change profile (joint ω.left ψ) (joint ω.right χ) t = _
  rw [profile_padded _ _ hψ hχ ht,h₁,h₂,add_assoc]

/-- Theorem 8 in posterior form. All s are covered, including both endpoints. -/
theorem noisy_readout (ρ σ : PairState) (h : 0 < saving ρ σ) :
    ∃ ω : BitState, ∀ s ∈ Icc (0:ℝ) 1,
      saving ρ σ / (50 * log (1 + 2 * max (cost ρ.state) (cost σ.state) / saving ρ σ)) *
        (2*s-1)^2 ≤ cost (ω.posterior s) - cost ω.input := by
  obtain ⟨a,ha,hb,hm⟩ := realize ρ σ
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := profile_lower a.left a.right ht
  simp only [ha,hb] at hl
  obtain ⟨t,δ,x,y,hd,hu,hv,hx,hy,hgain⟩ :=
    noisy _ _ _ _ h (continuous_profile _ _) hm hl
  obtain ⟨v,hv'⟩ := pad a hx hy
  have h₁ : t-δ ∈ Icc (0:ℝ) 1 := ⟨hu,by linarith⟩
  have h₂ : t+δ ∈ Icc (0:ℝ) 1 := ⟨by linarith,hv⟩
  let ω : BitState := ⟨_,_,flaggedAt v.left v.right (t-δ),flaggedAt v.left v.right (t+δ)⟩
  refine ⟨ω,?_⟩
  intro s hs
  have hf (u : ℝ) (h : u ∈ Icc (0:ℝ) 1) :
      profile ω.left ω.right u = profile v.left v.right ((1-u)*(t-δ)+u*(t+δ)) :=
    profile_nested _ _ h₁ h₂ h
  have he : cost ω.input = profile v.left v.right t := by
    have hh := hf (1/2) (by constructor <;> norm_num)
    rw [show (1-1/2)*(t-δ)+1/2*(t+δ) = t by ring, profile, flaggedAt_half] at hh
    exact hh
  have hm' : (1-s)*(t-δ)+s*(t+δ) ∈ Icc (0:ℝ) 1 := by
    have hh := sub_nonneg.mpr hs.2
    exact ⟨add_nonneg (mul_nonneg hh hu) (mul_nonneg hs.1 h₂.1),by
      linarith only [mul_le_mul_of_nonneg_left h₁.2 hh,mul_le_mul_of_nonneg_left hv hs.1]⟩
  rw [he,show cost (ω.posterior s) = _ from hf s hs, hv' _ hm',
    hv' t ⟨by linarith,by linarith⟩]
  exact hgain s hs

end EntanglementCost
end
end

/- EntanglementCost.Instrument -/
section
/-! Classical response probabilities on the two sectors of Alice's bit. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Set Real
open scoped Matrix ComplexOrder

theorem response (ω : BitState) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (((p+q)/2 : ℝ) : ℂ) • (ω.conditioned p q).matrix =
      ((p/2 : ℝ) : ℂ) • (joint (tag false) ω.left).matrix +
      ((q/2 : ℝ) : ℂ) • (joint (tag true) ω.right).matrix := by
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0,hq0]
  have ht : q/(p+q) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hq h.le, (div_le_one h).mpr (by linarith)⟩
  rw [BitState.conditioned,BitState.posterior,flaggedAt_eq ω.left ω.right ht]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, bias_entry, smul_eq_mul]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    show (p+q)/2 * (1-q/(p+q)) = p/2 by field_simp; ring,
    show (p+q)/2 * (q/(p+q)) = q/2 by field_simp]

/-- Ignoring the output of any finite classical channel exactly restores the input. -/
theorem ignore_report (ω : BitState) {I : Type} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    ∑ i, (((p i+q i)/2 : ℝ) : ℂ) • (ω.conditioned (p i) (q i)).matrix = ω.input.matrix := by
  simp only [fun i => response ω (hp i) (hq i), Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.sum_div, sp, sq]
  ext i j
  rw [BitState.input, flagged, half_entry, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  simp only [smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

end EntanglementCost
end
end

open EntanglementCost Nonadditivity Entropy Set Real

theorem solution (ρ σ : PairState) (h : 0 < saving ρ σ) :
    ∃ ω : BitState,
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 < p+q →
        saving ρ σ / (50 * log (1 + 2 * max (cost ρ.state) (cost σ.state) / saving ρ σ)) *
          (2*(q/(p+q))-1)^2 ≤ cost (ω.conditioned p q) - cost ω.input) ∧
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (((p+q)/2 : ℝ) : ℂ) • (ω.conditioned p q).matrix =
          ((p/2 : ℝ) : ℂ) • (joint (tag false) ω.left).matrix +
          ((q/2 : ℝ) : ℂ) • (joint (tag true) ω.right).matrix) ∧
      ∀ {I : Type} [Fintype I] (p q : I → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
        ∑ i, p i = 1 → ∑ i, q i = 1 →
          ∑ i, (((p i+q i)/2 : ℝ) : ℂ) • (ω.conditioned (p i) (q i)).matrix = ω.input.matrix := by
  obtain ⟨ω,hw⟩ := noisy_readout ρ σ h
  refine ⟨ω,?_,fun p q hp hq => response ω hp hq,?_⟩
  · exact fun p q hp hq hsum => hw _ ⟨div_nonneg hq hsum.le,
      (div_le_one hsum).mpr (by linarith only [hp])⟩
  · intro I inst p q hp hq sp sq
    exact ignore_report ω p q hp hq sp sq
