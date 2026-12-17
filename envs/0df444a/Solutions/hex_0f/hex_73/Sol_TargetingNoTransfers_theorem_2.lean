-- Prove2me | solution 1 for TargetingNoTransfers.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:41.803579+00:00
-- url     : https://prove2.me/submissions/38711f3c-d8bf-4fcb-8ac7-2e575808bdc6

import Theorems.hex_4d.hex_f3.Thm_TargetingNoTransfers_threshold_supply_slopes
import Theorems.hex_cf.hex_a7.Thm_TargetingNoTransfers_threshold_welfare_accounts
import Theorems.hex_af.hex_46.Thm_TargetingNoTransfers_two_point_threshold_optimizer
import Theorems.hex_0a.hex_ae.Thm_TargetingNoTransfers_two_threshold_menu
open MeasureTheory TargetingNoTransfers
private theorem weights (u v s : Pt 2) (hu : 0 < u 1) (hv : 0 < v 1) (hs : 0 < s 1)
    (ha : u 0 / u 1 < s 0 / s 1) (hb : s 0 / s 1 < v 0 / v 1) :
    ∃! m : ℝ × ℝ, 0 < m.1 ∧ 0 < m.2 ∧ m.1 • u + m.2 • v = s := by
  let D := v 0 * u 1 - u 0 * v 1
  have hD : 0 < D := sub_pos.mpr ((div_lt_div_iff₀ hu hv).mp (ha.trans hb))
  let A := v 0 * s 1 - s 0 * v 1
  let B := s 0 * u 1 - u 0 * s 1
  have hA : 0 < A := sub_pos.mpr ((div_lt_div_iff₀ hs hv).mp hb)
  have hB : 0 < B := sub_pos.mpr ((div_lt_div_iff₀ hu hs).mp ha)
  refine ⟨(A/D,B/D), ⟨div_pos hA hD, div_pos hB hD, ?_⟩, ?_⟩
  · ext i
    change A/D * u i + B/D * v i = s i
    field_simp [hD.ne']
    fin_cases i <;> dsimp [A,B,D] <;> ring
  · rintro ⟨a,b⟩ ⟨_,_,hab⟩
    have h0 := congrArg (fun z : Pt 2 => z 0) hab
    have h1 := congrArg (fun z : Pt 2 => z 1) hab
    change a*u 0+b*v 0=s 0 at h0
    change a*u 1+b*v 1=s 1 at h1
    apply Prod.ext <;> apply (eq_div_iff hD.ne').2
    · dsimp [A,D]; linear_combination (v 0)*h1-(v 1)*h0
    · dsimp [B,D]; linear_combination (u 1)*h0-(u 0)*h1

theorem solution (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ a b : ℝ, 0 < a → b < 1 → a < theta0 q 1 → theta0 q 1 < b →
      ∃! m : ℝ × ℝ, 0 < m.1 ∧ 0 < m.2 ∧ m.1 • phi2 P a + m.2 • phi2 P b = P.s) ∧
    (IsOptimal1 P.G P.lam P.s x ↔
      ∀ a b ma mb : ℝ, 0 < a → b < 1 → a < theta0 q 1 → theta0 q 1 < b → 0 < ma → 0 < mb →
        ma • phi2 P a + mb • phi2 P b = P.s →
        ma * w2 P a + mb * w2 P b ≤ P.s 0 / phi2 P (theta0 q 1) 0 * w2 P (theta0 q 1)) ∧
    (¬ IsOptimal1 P.G P.lam P.s x →
      ∃ r₁ r₂ b₁ b₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ 0 < b₁ ∧ 0 < b₂ ∧
        ∃ x₃ : Pt 2 → Pt 2, IsOptimal1 P.G P.lam P.s x₃ ∧
          (∀ θ ∈ simplex 2, x₃ θ ∈ menu3 r₁ r₂ b₁ b₂ ∧
            ∀ z ∈ menu3 r₁ r₂ b₁ b₂, dot θ z ≤ dot θ (x₃ θ)) ∧
          ∀ i, ∫ θ, x₃ θ i ∂P.G = P.s i) := by
  obtain ⟨pos, slope, ht0, ht1, heq⟩ := threshold_supply_slopes P hP q x hx
  obtain ⟨hpure, accounts⟩ := threshold_welfare_accounts P hP q x hx
  have feasible : IsFeasible1 P.G P.s x := by
    refine ⟨?_, ?_, fun i => ⟨(hx.2.2 i).1, (hx.2.2 i).2.le⟩⟩
    · intro θ ht j
      obtain ⟨i,_,hi⟩ := hx.2.1 θ ht
      rw [hi]
      simp only [PiLp.smul_apply, basisVec, mk, WithLp.ofLp_toLp, smul_eq_mul]
      split <;> simp [(hx.1 i).le]
    · intro θ ht τ hτ
      obtain ⟨i,hi,ei⟩ := hx.2.1 θ ht
      obtain ⟨j,_,ej⟩ := hx.2.1 τ hτ
      rw [ei,ej]
      simpa [dot,basisVec,mk,mul_ite] using hi j
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b ha hb hat htb
    apply weights _ _ _ (pos a ha (hat.trans ht1)) (pos b (ht0.trans htb) hb) (hP.2.1 1)
    · rw [heq]; exact slope _ _ ha hat ht1
    · rw [heq]; exact slope _ _ ht0 htb hb
  · intro ho a b ma mb ha hb hat htb hma hmb heq'
    obtain ⟨hf,hw,_⟩ := accounts a b ma mb ha (hat.trans htb) hb hma hmb heq'
    rw [← hw, ← hpure]
    exact ho.2 _ hf
  · intro htest
    by_contra hn
    obtain ⟨a,b,ma,mb,ha,hb,hat,htb,hma,hmb,heq',ho⟩ := two_point_threshold_optimizer P hP q x hx hn
    obtain ⟨_,hw,_⟩ := accounts a b ma mb ha (hat.trans htb) hb hma hmb heq'
    have hcomp := htest a b ma mb ha hb hat htb hma hmb heq'
    rw [← hw, ← hpure] at hcomp
    exact hn ⟨feasible, fun y hy => (ho.2 y hy).trans hcomp⟩
  · intro hn
    obtain ⟨a,b,ma,mb,ha,hb,hat,htb,hma,hmb,heq',ho⟩ := two_point_threshold_optimizer P hP q x hx hn
    have hab := hat.trans htb
    have hb0 := ha.trans hab
    have ha1 := hab.trans hb
    refine ⟨ma*a+mb*b,ma*(1-a)+mb*(1-b),mb*b,ma*(1-a),by positivity,by positivity,by positivity,
      by positivity,_,ho,fun θ ht => two_threshold_menu a b ma mb ha hab hb hma hmb θ ht,?_⟩
    exact (accounts a b ma mb ha hab hb hma hmb heq').2.2
