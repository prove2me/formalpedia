-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.hlawka_of_dual_extrapolation
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T23:36:29.128242+00:00
-- url     : https://prove2.me/submissions/0220b20e-182c-4862-bbe1-d1bcc7060f4b

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem affine_capacity {a b c S r W : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hba : b ≤ a) (hc : c = 6*a-2*b)
    (hr : r ≤ S) (hW : 12*a*S ≤ W) (hW0 : 0 ≤ W) :
    max 0 (4*a*S-c*(3*r-S)) * (c*r+b*(S-r)) ≤ W*a*(S-r) := by
  rcases le_total (4*a*S-c*(3*r-S)) 0 with h|h
  · rw [max_eq_left h,zero_mul]
    exact mul_nonneg (mul_nonneg hW0 ha.le) (sub_nonneg.mpr hr)
  · rw [max_eq_right h, hc]
    have pos : 0 ≤ (6*a-2*b)*(2*a-b)*(3*r-S)^2 :=
      mul_nonneg (mul_nonneg (by linarith only [ha,hba]) (by linarith only [ha,hba]))
        (sq_nonneg _)
    linarith only [pos, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW ha.le)
      (sub_nonneg.mpr hr)]

private theorem make_weights {a b c r s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hc : c = 6*a-2*b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x+y+z ∧
      x*(c*r+b*(s+t)) ≤ (x+y+z)*a*(s+t) ∧
      y*(c*s+b*(r+t)) ≤ (x+y+z)*a*(r+t) ∧
      z*(c*t+b*(r+s)) ≤ (x+y+z)*a*(r+s) := by
  let S := r+s+t
  by_cases h : S ≤ 0
  · have r0 : r = 0 := by unfold S at h; linarith
    have s0 : s = 0 := by unfold S at h; linarith
    have t0 : t = 0 := by unfold S at h; linarith
    exact ⟨1,1,1,by simp [r0,s0,t0]; norm_num⟩
  let w := fun u : ℝ => max 0 (4*a*S-c*(3*u-S))
  have lower (u : ℝ) : 4*a*S-c*(3*u-S) ≤ w u := le_max_right _ _
  have nonneg (u : ℝ) : 0 ≤ w u := le_max_left _ _
  have bound : 12*a*S ≤ w r+w s+w t := by
    have hold := add_le_add (add_le_add (lower r) (lower s)) (lower t)
    unfold S at hold ⊢
    linarith only [hold]
  have pos : 0 < w r+w s+w t := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) ha) (lt_of_not_ge h)) bound
  have cap {u : ℝ} (hu : u ≤ S) := affine_capacity ha hb hba hc hu bound pos.le
  refine ⟨w r,w s,w t,nonneg r,nonneg s,nonneg t,pos,?_,?_,?_⟩
  · rw [show s+t = S-r by unfold S; ring]
    exact cap (by unfold S; linarith)
  · rw [show r+t = S-s by unfold S; ring]
    exact cap (by unfold S; linarith)
  · rw [show r+s = S-t by unfold S; ring]
    exact cap (by unfold S; linarith)

private theorem transfer_side {a b c v r x y z W N f g h : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (hc : 0 < c)
    (hW : 0 < W) (eq : x+y+z = W) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : f ≤ N) (hg : g ≤ N) (hN : 0 ≤ N)
    (excess : (b+1)*f-h ≤ (b+r)*N ∨ (b+1)*g-h ≤ (b+r)*N)
    (pair : v*N ≤ c*(2*N-f-g)) (cap : z*(c*r+b*v) ≤ W*a*v) :
    (a+1)*(f+g) - W⁻¹*(x*f+y*g+z*h) ≤ (2*(a+1)-1)*N := by
  have pos : 0 ≤ W*a-z*b := by
    linarith only [mul_le_mul_of_nonneg_left hba hW.le,
      mul_le_mul_of_nonneg_right (show z ≤ W by linarith only [eq,hx,hy]) hb.le]
  have cost : z*r*N ≤ (W*a-z*b)*(2*N-f-g) := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [mul_le_mul_of_nonneg_right cap hN,
      mul_le_mul_of_nonneg_left pair pos]
  have own : (b+1)*(f+g)-h ≤ (2*b+1+r)*N := by
    have bpos : 0 ≤ b+1 := by linarith only [hb]
    rcases excess with e|e
    · linarith only [e,mul_le_mul_of_nonneg_left hg bpos]
    · linarith only [e,mul_le_mul_of_nonneg_left hf bpos]
  apply le_of_mul_le_mul_left _ hW
  rw [mul_sub, mul_inv_cancel_left₀ hW.ne']
  subst W
  linarith only [cost, mul_le_mul_of_nonneg_left own hz,
     mul_le_mul_of_nonneg_left hf hy,mul_le_mul_of_nonneg_left hg hx]

private theorem center {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : E → Prop) (N : E → ℝ) (f g h : E →ₗ[ℝ] ℝ)
    (hf : ∀ X, P X → |f X| ≤ N X) (hg : ∀ X, P X → |g X| ≤ N X)
    (hh : ∀ X, P X → |h X| ≤ N X)
    (K L : ℝ) (hL : 1 < L) (hK : L ≤ K)
    (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (er : ∀ X, P X → L*g X-f X ≤ (L-1+r)*N X ∨ L*h X-f X ≤ (L-1+r)*N X)
    (es : ∀ X, P X → L*f X-g X ≤ (L-1+s)*N X ∨ L*h X-g X ≤ (L-1+s)*N X)
    (et : ∀ X, P X → L*f X-h X ≤ (L-1+t)*N X ∨ L*g X-h X ≤ (L-1+t)*N X)
    (fg : ∀ X, P X → (r+s)*N X ≤ (6*(K-1)-2*(L-1))*(2*N X-f X-g X))
    (fh : ∀ X, P X → (r+t)*N X ≤ (6*(K-1)-2*(L-1))*(2*N X-f X-h X))
    (gh : ∀ X, P X → (s+t)*N X ≤ (6*(K-1)-2*(L-1))*(2*N X-g X-h X)) :
    ∃ u : E →ₗ[ℝ] ℝ, (∀ X, P X → u X ≤ N X) ∧
      (∀ X, P X → K*(f X+g X)-u X ≤ (2*K-1)*N X) ∧
      (∀ X, P X → K*(f X+h X)-u X ≤ (2*K-1)*N X) ∧
      (∀ X, P X → K*(g X+h X)-u X ≤ (2*K-1)*N X) := by
  have hb : 0 < L-1 := by linarith
  have hba : L-1 ≤ K-1 := by linarith
  have hc : 0 < 6*(K-1)-2*(L-1) := by linarith
  obtain ⟨x,y,z,hx,hy,hz,pos,capx,capy,capz⟩ :=
    make_weights (hb.trans_le hba) hb hba rfl hr hs ht
  let u : E →ₗ[ℝ] ℝ := (x+y+z)⁻¹ • (x • f+y • g+z • h)
  have formula (X : E) : u X = (x+y+z)⁻¹*(x*f X+y*g X+z*h X) := rfl
  have fm (X) (pp : P X) := (abs_le.mp (hf X pp)).2
  have gm (X) (pp : P X) := (abs_le.mp (hg X pp)).2
  have hm (X) (pp : P X) := (abs_le.mp (hh X pp)).2
  have nn (X) (pp : P X) := (abs_nonneg _).trans (hf X pp)
  refine ⟨u,?_,?_,?_,?_⟩
  · intro X pp
    rw [formula]
    apply le_of_mul_le_mul_left _ pos
    rw [mul_inv_cancel_left₀ pos.ne']
    linarith only [mul_le_mul_of_nonneg_left (fm X pp) hx,
      mul_le_mul_of_nonneg_left (gm X pp) hy,mul_le_mul_of_nonneg_left (hm X pp) hz]
  · intro X pp
    rw [formula]
    simpa only [sub_add_cancel] using
      transfer_side hb hba hc pos rfl hx hy hz (fm X pp) (gm X pp) (nn X pp)
        (h := h X) (r := t) (by simpa only [sub_add_cancel] using et X pp)
        (fg X pp) capz
  · intro X pp
    rw [formula]
    simpa only [sub_add_cancel,add_sub_cancel, show 1+(K-1) = K by ring, add_comm,add_assoc,add_left_comm] using
      transfer_side hb hba hc pos (by ac_rfl) hx hz hy (fm X pp) (hm X pp) (nn X pp)
        (h := g X) (r := s) (by simpa only [sub_add_cancel] using es X pp)
        (fh X pp) capy
  · intro X pp
    rw [formula]
    simpa only [sub_add_cancel,add_sub_cancel, show 1+(K-1) = K by ring, add_comm,add_assoc,add_left_comm] using
      transfer_side hb hba hc pos (by ac_rfl) hy hz hx (gm X pp) (hm X pp) (nn X pp)
        (h := f X) (r := r) (by simpa only [sub_add_cancel] using er X pp)
        (gh X pp) capx

theorem solution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L : ℝ) (hL : 1 < L) (hK : L ≤ K)
    (binary : ∀ F G : E →L[ℝ] ℝ, ‖F‖ = 1 → ‖G‖ = 1 →
       ‖L • F - G‖ + ‖L • G - F‖ - 2*(L-1) ≤
        (6*(K-1)-2*(L-1))*(2-‖F+G‖)) (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      K*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by
  rcases subsingleton_or_nontrivial E with h|h
  · simp [Subsingleton.elim A 0,Subsingleton.elim B 0,Subsingleton.elim C 0]
  obtain ⟨f,hf,ef⟩ := exists_dual_vector' ℝ (A+B)
  obtain ⟨g,hg,eg⟩ := exists_dual_vector' ℝ (A+C)
  obtain ⟨h,hh,eh⟩ := exists_dual_vector' ℝ (B+C)
  let err (F G : E →L[ℝ] ℝ) := ‖L • G - F‖ - (L-1)
  have nonneg (F G : E →L[ℝ] ℝ) (u : ‖F‖ = 1) (v : ‖G‖ = 1) :
      0 ≤ err F G := by
    have a := norm_sub_norm_le (L • G) F
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hL),v,u,mul_one] at a
    exact sub_nonneg.mpr a
  have eval (F : E →L[ℝ] ℝ) (X : E) : F X ≤ ‖F‖*‖X‖ :=
    (le_abs_self _).trans (F.le_opNorm _)
  have test (F : E →L[ℝ] ℝ) (u : ‖F‖ = 1) (X : E) (_ : True) : |F X| ≤ ‖X‖ := by
    simpa only [u,one_mul,Real.norm_eq_abs] using F.le_opNorm X
  have cost (F G : E →L[ℝ] ℝ) (X : E) :
      L*G X-F X ≤ (L-1+err F G)*‖X‖ := by
    unfold err
    rw [add_sub_cancel]
    exact eval (L • G-F) X
  have choose (F G H : E →L[ℝ] ℝ) (X : E) (_ : True) :
      L*G X-F X ≤ (L-1+min (err F G) (err F H))*‖X‖ ∨
      L*H X-F X ≤ (L-1+min (err F G) (err F H))*‖X‖ := by
    rcases min_choice (err F G) (err F H) with e|e
    · rw [e]; exact Or.inl (cost F G X)
    · rw [e]; exact Or.inr (cost F H X)
  have edge (F G : E →L[ℝ] ℝ) (u : ‖F‖ = 1) (v : ‖G‖ = 1)
      {r s : ℝ} (hr : r ≤ err F G) (hs : s ≤ err G F) (X : E) (_ : True) :
      (r+s)*‖X‖ ≤ (6*(K-1)-2*(L-1))*(2*‖X‖-F X-G X) := by
    have base : r+s ≤ (6*(K-1)-2*(L-1))*(2-‖F+G‖) := by
      unfold err at hr hs
      linarith only [binary F G u v,hr,hs]
    have sm : F X+G X ≤ ‖F+G‖*‖X‖ := eval (F+G) X
    linarith only [mul_le_mul_of_nonneg_right base (norm_nonneg X),
      mul_le_mul_of_nonneg_left sm (show 0 ≤ 6*(K-1)-2*(L-1) by linarith)]
  let r := min (err f g) (err f h)
  let s := min (err g f) (err g h)
  let t := min (err h f) (err h g)
  have rr : 0 ≤ r := le_min (nonneg f g hf hg) (nonneg f h hf hh)
  have ss : 0 ≤ s := le_min (nonneg g f hg hf) (nonneg g h hg hh)
  have tt : 0 ≤ t := le_min (nonneg h f hh hf) (nonneg h g hh hg)
  obtain ⟨u,hu,fg,fh,gh⟩ := center (fun _ => True) (fun X : E => ‖X‖)
    f.toLinearMap g.toLinearMap h.toLinearMap (test f hf) (test g hg) (test h hh)
    K L hL hK r s t rr ss tt (choose f g h) (choose g f h) (choose h f g)
    (edge f g hf hg (min_le_left _ _) (min_le_left _ _))
    (edge f h hf hh (min_le_right _ _) (min_le_left _ _))
    (edge g h hg hh (min_le_right _ _) (min_le_right _ _))
  have u0 := hu (A+B+C) trivial
  rw [map_add, map_add] at u0
  change f (A+B) = ‖A+B‖ at ef
  change g (A+C) = ‖A+C‖ at eg
  change h (B+C) = ‖B+C‖ at eh
  rw [← ef, ← eg, ← eh,map_add,map_add,map_add]
  have fa : K*(f A+g A)-u A ≤ _ := fg A trivial
  have fb : K*(f B+h B)-u B ≤ _ := fh B trivial
  have fc : K*(g C+h C)-u C ≤ _ := gh C trivial
  linarith only [u0,fa,fb,fc]

