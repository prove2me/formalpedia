-- Prove2me | Definitions.hex_58.hex_f0.Def_HCLS_A4
-- name    : HCLS_A4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:18:40.821541+00:00
-- url     : https://prove2.me/theorems/58f0e12d-1b67-5871-bdab-355455766c90
-- title:
--   HCLS library A4: pins, centers, residual identities
-- statement:
--   Library unit A4 for the hard-core local sampler: conditional unoccupied probabilities under pinnings, bounds on the occupation odds, accuracy of the rounded depth-h unfolding centers, and the exact identities for normalized residuals and for the root's unoccupied probability.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_ef.hex_da.Def_HCLS_A3
import Theorems.hex_34.hex_0c.Thm_HardCoreLocalSampling_Local_exact_recursion

section
namespace HCLS
open HardCoreLocalSampling.Local

set_option linter.unusedSectionVars false

namespace MBAux
open Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in

noncomputable def wt (G : SimpleGraph V) (lam : ℝ) (D I : Finset V) : ℝ :=
  if ExpanderBIS.HardCore.IsIndep G I ∧ ∀ x ∈ I, x ∉ D then lam ^ I.card else 0

noncomputable def Z (G : SimpleGraph V) (lam : ℝ) (D : Finset V) : ℝ :=
  ∑ I : Finset V, wt G lam D I

theorem compatible_deletion (D I : Finset V) :
    Compatible (deletionPinning D) I ↔ ∀ x ∈ I, x ∉ D := by
  constructor
  · intro h x hx hxD
    exact (h x).2 (by simp [deletionPinning, hxD]) hx
  · intro h x
    refine ⟨fun hx => ?_, fun hx hxI => h x hxI ?_⟩
    · simp only [deletionPinning] at hx
      split_ifs at hx
    · simp only [deletionPinning] at hx
      by_contra hxD
      rw [if_neg hxD] at hx
      cases hx

theorem weight_eq (G : SimpleGraph V) (lam : ℝ) (D I : Finset V) :
    conditionalWeight G lam (deletionPinning D) I = wt G lam D I := by
  unfold conditionalWeight wt
  by_cases h : ExpanderBIS.HardCore.IsIndep G I ∧ ∀ x ∈ I, x ∉ D
  · rw [if_pos h, if_pos ⟨h.1, (compatible_deletion D I).2 h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, (compatible_deletion D I).1 h'.2⟩)]

theorem odds_eq (G : SimpleGraph V) (lam : ℝ) (D : Finset V) (v : V) :
    deletionOdds G lam D v =
      (∑ I : Finset V, if v ∈ I then wt G lam D I else 0) /
        (∑ I : Finset V, if v ∉ I then wt G lam D I else 0) := by
  unfold deletionOdds
  simp only [weight_eq]
  try (congr 1 <;> exact Finset.sum_congr rfl fun I _ => by split_ifs <;> rfl)

theorem wt_nonneg (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam) (D I : Finset V) :
    0 ≤ wt G lam D I := by
  unfold wt; split_ifs
  · positivity
  · exact le_rfl

theorem Z_pos (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam) (D : Finset V) :
    0 < Z G lam D := by
  have h0 : wt G lam D ∅ = 1 := by
    unfold wt
    rw [if_pos ⟨fun u hu => by simp at hu, fun x hx => by simp at hx⟩]
    simp
  unfold Z
  calc (0 : ℝ) < wt G lam D ∅ := by rw [h0]; exact one_pos
    _ ≤ ∑ I : Finset V, wt G lam D I :=
      Finset.single_le_sum (fun I _ => wt_nonneg G lam hlam D I) (Finset.mem_univ _)

theorem split_sum (G : SimpleGraph V) (lam : ℝ) (D : Finset V) (u : V) :
    (∑ I : Finset V, if u ∈ I then wt G lam D I else 0) +
      (∑ I : Finset V, if u ∉ I then wt G lam D I else 0) = Z G lam D := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h : u ∈ I
  · rw [if_pos h, if_neg (not_not.2 h), add_zero]
  · rw [if_neg h, if_pos h, zero_add]

theorem den_eq (G : SimpleGraph V) (lam : ℝ) (D : Finset V) (u : V) :
    (∑ I : Finset V, if u ∉ I then wt G lam D I else 0) = Z G lam (insert u D) := by
  unfold Z
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hu : u ∈ I
  · rw [if_neg (not_not.2 hu)]
    unfold wt
    rw [if_neg]
    rintro ⟨-, h⟩
    exact h u hu (Finset.mem_insert_self u D)
  · rw [if_pos hu]
    have hc : (ExpanderBIS.HardCore.IsIndep G I ∧ ∀ x ∈ I, x ∉ D) ↔
        (ExpanderBIS.HardCore.IsIndep G I ∧ ∀ x ∈ I, x ∉ insert u D) := by
      constructor
      · rintro ⟨a, b⟩
        refine ⟨a, fun x hx hx' => ?_⟩
        rcases Finset.mem_insert.1 hx' with rfl | hx'
        · exact hu hx
        · exact b x hx hx'
      · rintro ⟨a, b⟩
        exact ⟨a, fun x hx hx' => b x hx (Finset.mem_insert_of_mem hx')⟩
    unfold wt
    by_cases h : ExpanderBIS.HardCore.IsIndep G I ∧ ∀ x ∈ I, x ∉ D
    · rw [if_pos h, if_pos (hc.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]

theorem odds_nonneg (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam) (D : Finset V) (v : V) :
    0 ≤ deletionOdds G lam D v := by
  rw [odds_eq]
  apply div_nonneg <;> apply Finset.sum_nonneg <;> intro I _ <;> split_ifs <;>
    first | exact wt_nonneg G lam hlam D I | exact le_rfl

theorem cw_nonneg (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam) (pin : Pinning V)
    (I : Finset V) : 0 ≤ conditionalWeight G lam pin I := by
  unfold conditionalWeight; split_ifs
  · positivity
  · exact le_rfl

theorem cw_ne_zero (G : SimpleGraph V) (lam : ℝ) (pin : Pinning V) (I : Finset V)
    (h : conditionalWeight G lam pin I ≠ 0) :
    ExpanderBIS.HardCore.IsIndep G I ∧ Compatible pin I := by
  unfold conditionalWeight at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem cP_pos (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam) (pin : Pinning V)
    (hfeas : Feasible G pin) : 0 < conditionalPartition G lam pin := by
  obtain ⟨I0, hI0, hc0⟩ := hfeas
  have h0 : conditionalWeight G lam pin I0 = lam ^ I0.card := by
    unfold conditionalWeight; rw [if_pos ⟨hI0, hc0⟩]
  unfold conditionalPartition
  calc (0 : ℝ) < conditionalWeight G lam pin I0 := by rw [h0]; positivity
    _ ≤ _ := Finset.single_le_sum (fun I _ => cw_nonneg G lam hlam pin I) (Finset.mem_univ _)

theorem unocc_one (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam) (pin : Pinning V)
    (hfeas : Feasible G pin) (v : V)
    (hz : ∀ I, v ∈ I → conditionalWeight G lam pin I = 0) :
    conditionalUnoccupied G lam pin v = 1 := by
  have hZ := cP_pos G lam hlam pin hfeas
  unfold conditionalUnoccupied conditionalMass
  rw [Finset.sum_congr rfl (g := fun I => conditionalWeight G lam pin I /
    conditionalPartition G lam pin)]
  · rw [← Finset.sum_div]; exact div_self hZ.ne'
  · intro I _
    by_cases h : v ∈ I
    · simp [h, hz I h]
    · simp [h]

theorem transfer (G : SimpleGraph V) (lam : ℝ) (pin : Pinning V) (hfeas : Feasible G pin)
    (O P : Finset V) (hO : ∀ x, x ∈ O ↔ pin x = .occupied)
    (hP : ∀ x, x ∈ P ↔ (pin x = .unoccupied ∨ pin x = .occupied ∨
      ∃ u, pin u = .occupied ∧ G.Adj x u))
    (f : Finset V → ℝ) :
    ∑ I : Finset V, f I * conditionalWeight G lam pin I =
      ∑ J : Finset V, lam ^ O.card * (f (O ∪ J) * wt G lam P J) := by
  obtain ⟨I0, hI0, hc0⟩ := hfeas
  have hOI0 : O ⊆ I0 := fun x hx => ((hc0 x).1 ((hO x).1 hx))
  have hOP : O ⊆ P := fun x hx => (hP x).2 (Or.inr (Or.inl ((hO x).1 hx)))

  have hA : ∀ J : Finset V, (∀ x ∈ J, x ∉ P) →
      conditionalWeight G lam pin (O ∪ J) = lam ^ O.card * wt G lam P J := by
    intro J hJ
    have hdisj : Disjoint O J := by
      rw [Finset.disjoint_left]; intro x hxO hxJ; exact hJ x hxJ (hOP hxO)
    unfold conditionalWeight wt
    by_cases hind : ExpanderBIS.HardCore.IsIndep G J
    · have hc : ExpanderBIS.HardCore.IsIndep G (O ∪ J) ∧ Compatible pin (O ∪ J) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
          · exact hI0 a (hOI0 ha) b (hOI0 hb) hab
          · exact hJ b hb ((hP b).2 (Or.inr (Or.inr ⟨a, (hO a).1 ha, hab.symm⟩)))
          · exact hJ a ha ((hP a).2 (Or.inr (Or.inr ⟨b, (hO b).1 hb, hab⟩)))
          · exact hind a ha b hb hab
        · intro x
          refine ⟨fun hx => Finset.mem_union_left _ ((hO x).2 hx), fun hx hxm => ?_⟩
          rcases Finset.mem_union.1 hxm with h1 | h1
          · rw [(hO x).1 h1] at hx; cases hx
          · exact hJ x h1 ((hP x).2 (Or.inl hx))
      rw [if_pos hc, if_pos ⟨hind, hJ⟩, Finset.card_union_of_disjoint hdisj, pow_add]
    · rw [if_neg (fun h => hind (fun a ha b hb => h.1 a (Finset.mem_union_right _ ha) b
        (Finset.mem_union_right _ hb))), if_neg (fun h => hind h.1), mul_zero]

  have hB : ∀ I : Finset V, conditionalWeight G lam pin I ≠ 0 →
      O ⊆ I ∧ ∀ x ∈ I \ O, x ∉ P := by
    intro I hI
    obtain ⟨hind, hc⟩ := cw_ne_zero G lam pin I hI
    refine ⟨fun x hx => (hc x).1 ((hO x).1 hx), fun x hx hxP => ?_⟩
    rw [Finset.mem_sdiff] at hx
    rcases (hP x).1 hxP with h1 | h1 | ⟨u, hu, hxu⟩
    · exact (hc x).2 h1 hx.1
    · exact hx.2 ((hO x).2 h1)
    · exact hind x hx.1 u ((hc u).1 hu) hxu
  have hC : ∀ J : Finset V, wt G lam P J ≠ 0 → ∀ x ∈ J, x ∉ P := by
    intro J hJ
    unfold wt at hJ
    split_ifs at hJ with h1
    · exact h1.2
    · exact absurd rfl hJ
  apply Finset.sum_bij_ne_zero (fun I _ _ => I \ O)
  · intros; exact Finset.mem_univ _
  · intro I₁ _ h₁ I₂ _ h₂ he
    have e1 := (hB I₁ (right_ne_zero_of_mul h₁)).1
    have e2 := (hB I₂ (right_ne_zero_of_mul h₂)).1
    rw [← Finset.union_sdiff_of_subset e1, ← Finset.union_sdiff_of_subset e2, he]
  · intro J _ hJ
    have hJ' : wt G lam P J ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hJ)
    have hJP := hC J hJ'
    have hdisj : Disjoint O J := by
      rw [Finset.disjoint_left]; intro x hxO hxJ; exact hJP x hxJ (hOP hxO)
    refine ⟨O ∪ J, Finset.mem_univ _, ?_, Finset.union_sdiff_cancel_left hdisj⟩
    rw [hA J hJP]
    intro h0; apply hJ; rw [← h0]; ring
  · intro I _ hI
    obtain ⟨e1, e2⟩ := hB I (right_ne_zero_of_mul hI)
    rw [show lam ^ O.card * (f (O ∪ I \ O) * wt G lam P (I \ O)) =
      f (O ∪ I \ O) * (lam ^ O.card * wt G lam P (I \ O)) by ring,
      ← hA (I \ O) e2, Finset.union_sdiff_of_subset e1]

end

end MBAux

section Pins
variable (I : LocalInstance) (lam : ℝ) (hlam : 0 < lam)
include hlam

theorem cond_unocc_occupied (hfeas : Feasible I.graph I.pin) (v : I.vertices)
    (hv : I.pin v = .occupied) : conditionalUnoccupied I.graph lam I.pin v = 0 := by
  have _h := hlam
  unfold conditionalUnoccupied conditionalMass
  apply Finset.sum_eq_zero
  intro J _
  by_cases h : v ∈ J
  · simp [h]
  · have hw : conditionalWeight I.graph lam I.pin J = 0 := by
      by_contra hne
      exact h (((MBAux.cw_ne_zero _ _ _ _ hne).2 v).1 hv)
    simp [h, hw]

theorem cond_unocc_unoccupied (hfeas : Feasible I.graph I.pin) (v : I.vertices)
    (hv : I.pin v = .unoccupied) : conditionalUnoccupied I.graph lam I.pin v = 1 := by
  apply MBAux.unocc_one _ _ hlam _ hfeas
  intro J hJ
  by_contra hne
  exact ((MBAux.cw_ne_zero _ _ _ _ hne).2 v).2 hv hJ

theorem cond_unocc_forced (hfeas : Feasible I.graph I.pin) (v u : I.vertices)
    (huv : I.graph.Adj v u) (hu : I.pin u = .occupied) :
    conditionalUnoccupied I.graph lam I.pin v = 1 := by
  apply MBAux.unocc_one _ _ hlam _ hfeas
  intro J hJ
  by_contra hne
  obtain ⟨hind, hc⟩ := MBAux.cw_ne_zero _ _ _ _ hne
  exact hind v hJ u ((hc u).1 hu) huv

theorem cond_unocc_free (hfeas : Feasible I.graph I.pin) (v : I.vertices)
    (hv : v ∉ I.pinDeleted) :
    conditionalUnoccupied I.graph lam I.pin v = 1 / (1 + deletionOdds I.graph lam I.pinDeleted v) := by
  classical
  set O : Finset I.vertices := Finset.univ.filter fun x => I.pin x = .occupied with hOdef
  set P := I.pinDeleted with hPdef
  have hO : ∀ x, x ∈ O ↔ I.pin x = .occupied := by intro x; simp [hOdef]
  have hP : ∀ x, x ∈ P ↔ (I.pin x = .unoccupied ∨ I.pin x = .occupied ∨
      ∃ u, I.pin u = .occupied ∧ I.graph.Adj x u) := by
    intro x; simp [hPdef, LocalInstance.pinDeleted]
  have hvO : v ∉ O := fun h => hv ((hP v).2 (Or.inr (Or.inl ((hO v).1 h))))
  have hT := MBAux.transfer I.graph lam I.pin hfeas O P hO hP
  have hZ : conditionalPartition I.graph lam I.pin = lam ^ O.card * MBAux.Z I.graph lam P := by
    have := hT (fun _ => 1)
    simp only [one_mul] at this
    unfold conditionalPartition MBAux.Z
    rw [this, Finset.mul_sum]
  have hN : (∑ J : Finset I.vertices, if v ∉ J then conditionalWeight I.graph lam I.pin J else 0) =
      lam ^ O.card * ∑ J : Finset I.vertices, if v ∉ J then MBAux.wt I.graph lam P J else 0 := by
    have := hT (fun J => if v ∉ J then 1 else 0)
    rw [Finset.mul_sum]
    convert this using 2 with J _ J _
    · split_ifs <;> simp
    · have : v ∉ O ∪ J ↔ v ∉ J := by simp [hvO]
      by_cases hJ : v ∉ J
      · rw [if_pos hJ, if_pos (this.2 hJ)]; ring
      · rw [if_neg hJ, if_neg (fun h => hJ (this.1 h))]; ring
  have hlpos : 0 < lam ^ O.card := pow_pos hlam _
  have hden := MBAux.den_eq I.graph lam P v
  have hdenpos : 0 < ∑ J : Finset I.vertices, if v ∉ J then MBAux.wt I.graph lam P J else 0 := by
    rw [hden]; exact MBAux.Z_pos _ _ hlam _
  have hsplit := MBAux.split_sum I.graph lam P v
  have hZpos := MBAux.Z_pos I.graph lam hlam P
  unfold conditionalUnoccupied conditionalMass
  rw [Finset.sum_congr rfl (g := fun J => (if v ∉ J then conditionalWeight I.graph lam I.pin J
    else 0) / conditionalPartition I.graph lam I.pin) (fun J _ => by split_ifs <;> simp)]
  rw [← Finset.sum_div, hN, hZ, MBAux.odds_eq, ← hsplit]
  field_simp
  ring

end Pins

namespace MBAux

theorem sinh_mvt (x y : ℝ) (hxy : y < x) :
    ∃ c ∈ Set.Ioo y x, Real.sinh x - Real.sinh y = Real.cosh c * (x - y) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hxy
    Real.continuous_sinh.continuousOn (fun x _ => Real.hasDerivAt_sinh x)
  refine ⟨c, hc, ?_⟩
  rw [h]; field_simp [(sub_pos.2 hxy).ne']

theorem abs_le_sinh (x y : ℝ) : |x - y| ≤ |Real.sinh x - Real.sinh y| := by
  have key : ∀ x y : ℝ, y < x → |x - y| ≤ |Real.sinh x - Real.sinh y| := by
    intro x y hxy
    obtain ⟨c, -, h⟩ := sinh_mvt x y hxy
    rw [h, abs_mul, abs_of_pos (Real.cosh_pos c)]
    have := Real.one_le_cosh c
    nlinarith [abs_nonneg (x - y)]
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm, abs_sub_comm (Real.sinh x)]; exact key y x h
  · subst h; simp
  · exact key x y h

theorem sinh_le (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |Real.sinh x - Real.sinh y| ≤ Real.cosh M * |x - y| := by
  have key : ∀ x y : ℝ, |x| ≤ M → |y| ≤ M → y < x →
      |Real.sinh x - Real.sinh y| ≤ Real.cosh M * |x - y| := by
    intro x y hx hy hxy
    obtain ⟨c, hc, h⟩ := sinh_mvt x y hxy
    rw [h, abs_mul, abs_of_pos (Real.cosh_pos c)]
    have hM : 0 ≤ M := le_trans (abs_nonneg _) hx
    have hcM : |c| ≤ |M| := by
      rw [abs_of_nonneg hM, abs_le]
      rw [abs_le] at hx hy
      constructor <;> linarith [hc.1, hc.2]
    have := Real.cosh_le_cosh.2 hcM
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy hx h
  · subst h; simp
  · exact key x y hx hy h

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)

theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem phi_mono {a b : ℝ} (h : a ≤ b) : phi a ≤ phi b :=
  Real.arsinh_le_arsinh.2 (Real.sqrt_le_sqrt h)

theorem sinh_phi (t : ℝ) : Real.sinh (phi t) = Real.sqrt t := Real.sinh_arsinh _

theorem phi_lip (a b : ℝ) : |phi a - phi b| ≤ |Real.sqrt a - Real.sqrt b| := by
  have := abs_le_sinh (phi a) (phi b)
  rwa [sinh_phi, sinh_phi] at this

theorem phi_le_sqrt (t : ℝ) : phi t ≤ Real.sqrt t := by
  have := phi_lip t 0
  simp only [phi_zero, sub_zero, Real.sqrt_zero] at this
  rw [abs_of_nonneg (phi_nonneg t), abs_of_nonneg (Real.sqrt_nonneg t)] at this
  exact this

theorem conv (L a b : ℝ) (ha0 : 0 ≤ a) (haL : a ≤ L) (hb0 : 0 ≤ b) (hbL : b ≤ L) :
    |a - b| ≤ (1 + 2 * L) * |phi a - phi b| := by
  have hL : 0 ≤ L := le_trans ha0 haL
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt (1 + L) * |phi a - phi b| := by
    have hc : Real.cosh (phi L) = Real.sqrt (1 + L) := by
      rw [phi, Real.cosh_arsinh, Real.sq_sqrt hL]
    rw [← hc, ← sinh_phi a, ← sinh_phi b]
    apply sinh_le
    · rw [abs_of_nonneg (phi_nonneg a)]; exact phi_mono haL
    · rw [abs_of_nonneg (phi_nonneg b)]; exact phi_mono hbL
  have h2 : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have h3 : Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt L := by
    linarith [Real.sqrt_le_sqrt haL, Real.sqrt_le_sqrt hbL]
  have h4 : 2 * Real.sqrt L * Real.sqrt (1 + L) ≤ 1 + 2 * L := by
    nlinarith [sq_nonneg (Real.sqrt L - Real.sqrt (1 + L)), Real.sq_sqrt hL,
      Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 + L)]
  rw [h2]
  calc |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b)
      ≤ (Real.sqrt (1 + L) * |phi a - phi b|) * (2 * Real.sqrt L) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = (2 * Real.sqrt L * Real.sqrt (1 + L)) * |phi a - phi b| := by ring
    _ ≤ (1 + 2 * L) * |phi a - phi b| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)

theorem sqrt_diff (u G R e : ℝ) (hR : 0 < R) (hRG : R ≤ G) (hu0 : 0 ≤ u) (huG : u ≤ G)
    (hlo : G - e < u) : |Real.sqrt u - Real.sqrt G| ≤ e / Real.sqrt R := by
  have hsR := Real.sqrt_pos.2 hR
  have hsu := Real.sqrt_le_sqrt huG
  have hsRG := Real.sqrt_le_sqrt hRG
  rw [abs_sub_comm, abs_of_nonneg (by linarith), le_div_iff₀ hsR]
  have hprod : (Real.sqrt G - Real.sqrt u) * (Real.sqrt G + Real.sqrt u) = G - u := by
    nlinarith [Real.sq_sqrt hu0, Real.sq_sqrt (le_trans hu0 huG)]
  nlinarith [Real.sqrt_nonneg u]

theorem Gmap_le {d : ℕ} (lam : ℝ) (hlam : 0 ≤ lam) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Gmap lam x ≤ lam := by
  unfold Gmap
  have : ∏ i, (1 + x i)⁻¹ ≤ 1 :=
    Finset.prod_le_one (fun i _ => inv_nonneg.2 (by linarith [hx i]))
      (fun i _ => inv_le_one_of_one_le₀ (by linarith [hx i]))
  nlinarith

theorem Gmap_nonneg {d : ℕ} (lam : ℝ) (hlam : 0 ≤ lam) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ Gmap lam x := by
  unfold Gmap
  exact mul_nonneg hlam (Finset.prod_nonneg fun i _ => inv_nonneg.2 (by linarith [hx i]))

theorem Gmap_ge {d : ℕ} (Δ : ℕ) (hd : d ≤ Δ) (lam : ℝ) (hlam : 0 < lam) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxl : ∀ i, x i ≤ lam) :
    lam / (1 + lam) ^ Δ ≤ Gmap lam x := by
  unfold Gmap
  have h1 : ∏ _i : Fin d, (1 + lam)⁻¹ ≤ ∏ i, (1 + x i)⁻¹ :=
    Finset.prod_le_prod (fun i _ => by positivity)
      (fun i _ => inv_anti₀ (by linarith [hx i]) (by linarith [hxl i]))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ((1 + lam)⁻¹) ^ Δ ≤ ((1 + lam)⁻¹) ^ d :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hd
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) hlam.le

theorem cast_lam (lam : ℚ) (hlam : 0 < lam) :
    ((lam.num.toNat : ℕ) : ℝ) / (lam.den : ℝ) = (lam : ℝ) := by
  have h : ((lam.num.toNat : ℕ) : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hlam.le)
  have h' : ((lam.num.toNat : ℕ) : ℝ) = ((lam.num : ℤ) : ℝ) := by
    rw [← h]; norm_cast
  rw [h', Rat.cast_def]

theorem roundNode_bounds (lam : ℚ) (hlam : 0 < lam) (k n : ℕ) (g : Fin n → ℕ) :
    ((roundNode lam k ((List.finRange n).map g) : ℝ) / 2 ^ k ≤
        Gmap (lam : ℝ) (fun i => (g i : ℝ) / 2 ^ k)) ∧
    (Gmap (lam : ℝ) (fun i => (g i : ℝ) / 2 ^ k) - 1 / 2 ^ k <
        (roundNode lam k ((List.finRange n).map g) : ℝ) / 2 ^ k) := by
  unfold roundNode
  rw [List.length_map, List.length_finRange, List.map_map, ← Fin.prod_univ_def]
  set A := lam.num.toNat * 2 ^ (k * (n + 1)) with hA
  set B := lam.den * ∏ i : Fin n, (Function.comp (fun r => 2 ^ k + r) g) i with hB
  have hBpos : 0 < B := Nat.mul_pos lam.den_pos
    (Finset.prod_pos fun i _ => by simp only [Function.comp]; positivity)
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hval : (A : ℝ) / B = 2 ^ k * Gmap (lam : ℝ) (fun i => (g i : ℝ) / 2 ^ k) := by
    rw [hA, hB]
    unfold Gmap
    simp only [Function.comp]
    push_cast
    rw [← cast_lam lam hlam]
    have hprod : ∏ i : Fin n, (1 + (g i : ℝ) / 2 ^ k)⁻¹ =
        (2 ^ k) ^ n / ∏ i : Fin n, ((2 : ℝ) ^ k + g i) := by
      rw [Finset.prod_congr rfl (g := fun i => (2 : ℝ) ^ k / (2 ^ k + g i)) (fun i _ => by
        field_simp), Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod]
    have hP : (0 : ℝ) < ∏ i : Fin n, ((2 : ℝ) ^ k + g i) :=
      Finset.prod_pos fun i _ => by positivity
    have hden : (0 : ℝ) < lam.den := by exact_mod_cast lam.den_pos
    rw [pow_mul, pow_succ]
    field_simp
  have hdm := Nat.div_add_mod A B
  have hml := Nat.mod_lt A hBpos
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hq : ((A / B : ℕ) : ℝ) ≤ (A : ℝ) / B := Nat.cast_div_le
  have hq2 : (A : ℝ) / B < ((A / B : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hBr]
    have : (A : ℝ) = B * ((A / B : ℕ) : ℝ) + ((A % B : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hml' : ((A % B : ℕ) : ℝ) < B := by exact_mod_cast hml
    nlinarith
  rw [hval] at hq hq2
  constructor
  · rw [div_le_iff₀ hK]; linarith
  · rw [lt_div_iff₀ hK, sub_mul, div_mul_cancel₀ _ hK.ne']; linarith

section Graph
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem length_eq (G : SimpleGraph V) (D : Finset V) (v : V) :
    (orderedNeighbors G D v).length = residualDegree G D v := by
  classical
  unfold orderedNeighbors residualDegree
  rw [Finset.length_sort]
  congr 1
  convert rfl

theorem resdeg_le (Δ : ℕ) (G : SimpleGraph V) (hG : MaxDegreeLE G Δ) (D : Finset V) (v : V) :
    residualDegree G D v ≤ Δ := by
  classical
  have h := hG v
  unfold residualDegree at h ⊢
  refine le_trans (Finset.card_le_card ?_) h
  intro x hx
  simp only [Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1, by simp⟩

theorem mem_ordered (G : SimpleGraph V) (D : Finset V) (v u : V) :
    u ∈ orderedNeighbors G D v ↔ G.Adj v u ∧ u ∉ D := by
  classical
  unfold orderedNeighbors
  simp [Finset.mem_sort, SimpleGraph.mem_neighborFinset]

theorem child_not_mem (G : SimpleGraph V) (D : Finset V) (v : V)
    (i : Fin (orderedNeighbors G D v).length) :
    (orderedNeighbors G D v)[i.val] ∉ childDeleted G D v i := by
  classical
  have hnd : (orderedNeighbors G D v).Nodup := by
    unfold orderedNeighbors; exact Finset.sort_nodup _ _
  have hu := (mem_ordered G D v _).1 (List.getElem_mem (l := orderedNeighbors G D v) i.isLt)
  unfold childDeleted
  intro hmem
  simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at hmem
  rcases hmem with h | h | h
  · exact hu.2 h
  · rw [h] at hu; exact G.irrefl hu.1
  · have ht := List.take_succ_eq_append_getElem (l := orderedNeighbors G D v) i.isLt
    have hnd2 := hnd.sublist (List.take_sublist (i.val + 1) _)
    rw [ht, List.nodup_append] at hnd2
    exact hnd2.2.2 _ h _ (List.mem_singleton_self _) rfl

theorem unfold_succ (G : SimpleGraph V) (lam : ℚ) (k j : ℕ) (D : Finset V) (v : V) :
    unfoldR G lam k (j + 1) D v = roundNode lam k ((List.finRange (orderedNeighbors G D v).length).map
      fun i => unfoldR G lam k j (childDeleted G D v i) ((orderedNeighbors G D v)[i.val])) := by
  rw [unfoldR, childContexts, List.map_map]; rfl

theorem odds_le (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (G : SimpleGraph V)
    (hG : MaxDegreeLE G Δ) (D : Finset V) (v : V) (hv : v ∉ D) :
    deletionOdds G lam D v ≤ lam := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast hs.2.1
  rw [(exact_recursion G lam hs.1 hs.2.1 hs.2.2 hG D v hv).1]
  exact Gmap_le _ hl.le _ fun i => odds_nonneg _ _ hl _ _

theorem unfold_le (lam : ℚ) (hlam : 0 < lam) (G : SimpleGraph V) (k : ℕ) :
    ∀ j D v, (unfoldR G lam k j D v : ℝ) / 2 ^ k ≤ lam
  | 0, D, v => by simp [unfoldR]; exact_mod_cast hlam.le
  | j + 1, D, v => by
    rw [unfold_succ]
    exact (roundNode_bounds lam hlam k _ _).1.trans
      (Gmap_le _ (by exact_mod_cast hlam.le) _ fun i => by positivity)

theorem unfold_lo (Δ : ℕ) (lam : ℚ) (hlam : 0 < lam) (G : SimpleGraph V) (hG : MaxDegreeLE G Δ)
    (k j : ℕ) (D : Finset V) (v : V) :
    (RloQ Δ lam : ℝ) - 1 / 2 ^ k < (unfoldR G lam k (j + 1) D v : ℝ) / 2 ^ k ∧
    (RloQ Δ lam : ℝ) ≤ Gmap (lam : ℝ) (fun i : Fin (orderedNeighbors G D v).length =>
      (unfoldR G lam k j (childDeleted G D v i) ((orderedNeighbors G D v)[i.val]) : ℝ) / 2 ^ k) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hG' := Gmap_ge Δ ((length_eq G D v).trans_le (resdeg_le Δ G hG D v)) (lam : ℝ) hl
    (fun i : Fin (orderedNeighbors G D v).length =>
      (unfoldR G lam k j (childDeleted G D v i) ((orderedNeighbors G D v)[i.val]) : ℝ) / 2 ^ k)
    (fun i => by positivity) (fun i => unfold_le lam hlam G k _ _ _)
  have hR : (RloQ Δ lam : ℝ) = lam / (1 + lam) ^ Δ := by unfold RloQ; push_cast; rfl
  rw [hR]
  refine ⟨?_, hG'⟩
  rw [unfold_succ]
  linarith [(roundNode_bounds lam hlam k _ (fun i : Fin (orderedNeighbors G D v).length =>
      unfoldR G lam k j (childDeleted G D v i) ((orderedNeighbors G D v)[i.val]))).2]

end Graph

end MBAux

namespace MBAux

theorem params_err (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    (rhobQ Δ lam : ℝ) ^ hP Δ lam * phi lam +
        (1 / 2 ^ kP Δ lam) / Real.sqrt (RloQ Δ lam) / (gQ Δ lam) ≤ deltaYQ Δ lam ∧
      (1 : ℝ) / 2 ^ kP Δ lam ≤ (RloQ Δ lam : ℝ) / 2 := by
  obtain ⟨hg0, hg1, hR0, hR1, he0, hd0, hdy0, -, -⟩ := params_facts Δ lam hs
  have hl0 : (0 : ℚ) < lam := hs.2.1

  have he1 : etaQ Δ lam ≤ 1 := by
    unfold etaQ
    have hΔ : (3 : ℚ) ≤ Δ := by exact_mod_cast hs.1
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul hg1 hR1.le hR0.le (by norm_num : (0:ℚ) ≤ 1/2)]
  have hdl1 : deltaQ Δ lam ≤ 1 := by
    unfold deltaQ
    rw [div_le_one (by norm_num)]
    have := mul_le_mul (mul_le_mul hg1 he1 he0.le (by norm_num)) hR1.le hR0.le (by positivity)
    nlinarith
  have hdy1 : deltaYQ Δ lam ≤ 1 := by
    unfold deltaYQ
    rw [div_le_one (by positivity)]
    nlinarith
  have hhQ : 2 * (1 + lam) / (deltaYQ Δ lam * gQ Δ lam) ≤ (hP Δ lam : ℚ) := by
    have h1 := Nat.le_ceil (2 * (1 + lam) / (deltaYQ Δ lam * gQ Δ lam))
    have h2 : (hP Δ lam : ℚ) = (⌈2 * (1 + lam) / (deltaYQ Δ lam * gQ Δ lam)⌉₊ : ℚ) + 1 := by
      unfold hP; push_cast; rfl
    rw [h2]; linarith
  have hkQ : 2 / (deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam) < (kP Δ lam : ℚ) := by
    have h1 := Nat.le_ceil (2 / (deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam))
    have h2 : (kP Δ lam : ℚ) = (⌈2 / (deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam)⌉₊ : ℚ) + 1 := by
      unfold kP; push_cast; rfl
    rw [h2]; linarith
  have hh : ((2 * (1 + lam) / (deltaYQ Δ lam * gQ Δ lam) : ℚ) : ℝ) ≤ (hP Δ lam : ℝ) := by
    exact_mod_cast hhQ
  have hk : ((2 / (deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam) : ℚ) : ℝ) < (2 : ℝ) ^ kP Δ lam := by
    have h3 : (kP Δ lam : ℝ) < (2 : ℝ) ^ kP Δ lam := by exact_mod_cast Nat.lt_two_pow_self
    have : ((2 / (deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam) : ℚ) : ℝ) < (kP Δ lam : ℝ) := by
      exact_mod_cast hkQ
    linarith
  push_cast at hh hk

  set g : ℝ := ((gQ Δ lam : ℚ) : ℝ) with hgdef
  set R : ℝ := ((RloQ Δ lam : ℚ) : ℝ) with hRdef
  set dy : ℝ := ((deltaYQ Δ lam : ℚ) : ℝ) with hdydef
  set L : ℝ := ((lam : ℚ) : ℝ) with hLdef
  have g0 : 0 < g := by rw [hgdef]; exact_mod_cast hg0
  have g1 : g ≤ 1 / 2 := by
    rw [hgdef]; have := (Rat.cast_le (K := ℝ)).2 hg1; push_cast at this; exact this
  have R0 : 0 < R := by rw [hRdef]; exact_mod_cast hR0
  have R1 : R < 1 := by rw [hRdef]; exact_mod_cast hR1
  have dy0 : 0 < dy := by rw [hdydef]; exact_mod_cast hdy0
  have dy1 : dy ≤ 1 := by rw [hdydef]; exact_mod_cast hdy1
  have L0 : 0 < L := by rw [hLdef]; exact_mod_cast hl0
  have hrho : (rhobQ Δ lam : ℝ) = 1 - g := by
    rw [hgdef]; unfold gQ; push_cast; ring
  set K : ℝ := (2 : ℝ) ^ kP Δ lam with hKdef
  have K0 : 0 < K := by positivity
  have hKR : 2 < K * (dy * g * R) := by
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  set h := hP Δ lam

  have hpow : (1 - g) ^ h * (1 + h * g) ≤ 1 := by
    have b1 : 1 + h * g ≤ (1 + g) ^ h := one_add_mul_le_pow (by linarith) h
    have b2 : (1 - g) ^ h * (1 + g) ^ h ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have b3 : 0 ≤ (1 - g) ^ h := pow_nonneg (by linarith) _
    nlinarith
  have hphi : phi L ≤ 1 + L := by
    have := phi_le_sqrt L
    nlinarith [Real.sq_sqrt L0.le, sq_nonneg (Real.sqrt L - 1)]
  have hhg : 2 * (1 + L) ≤ h * g * dy := by
    rw [div_le_iff₀ (by positivity)] at hh; linarith
  have t1 : (1 - g) ^ h * phi L ≤ dy / 2 := by
    have b3 : 0 ≤ (1 - g) ^ h := pow_nonneg (by linarith) _
    have hphi0 := phi_nonneg L

    have : (1 - g) ^ h * (1 + L) * (2 * (1 + L)) ≤ (1 + L) * dy := by
      have h1 := mul_le_mul_of_nonneg_left hhg (mul_nonneg b3 (by linarith : (0:ℝ) ≤ 1 + L))
      have hp2 : (1 - g) ^ h * (h * g) ≤ 1 := by nlinarith
      have h2 : (1 - g) ^ h * (1 + L) * (h * g * dy) ≤ (1 + L) * dy :=
        calc (1 - g) ^ h * (1 + L) * (h * g * dy) = ((1 - g) ^ h * (h * g)) * ((1 + L) * dy) := by
              ring
          _ ≤ 1 * ((1 + L) * dy) := mul_le_mul_of_nonneg_right hp2 (by positivity)
          _ = (1 + L) * dy := one_mul _
      linarith
    have hL1 : 0 < 1 + L := by linarith
    have : (1 - g) ^ h * (1 + L) ≤ dy / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hphi b3]
  have t2 : 1 / K / Real.sqrt R / g ≤ dy / 2 := by
    have s0 := Real.sqrt_pos.2 R0
    have s1 : Real.sqrt R ≤ 1 := by rw [Real.sqrt_le_one]; exact R1.le
    have hRs : R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt R0.le).symm
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : K * (dy * g * R) ≤ K * Real.sqrt R * g * dy :=
      calc K * (dy * g * R) = (K * dy * g * Real.sqrt R) * Real.sqrt R := by
            linear_combination (K * dy * g) * hRs
        _ ≤ (K * dy * g * Real.sqrt R) * 1 := mul_le_mul_of_nonneg_left s1 (by positivity)
        _ = K * Real.sqrt R * g * dy := by ring
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hrho]; linarith
  · rw [div_le_div_iff₀ K0 (by norm_num)]
    have : dy * g ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ K * R)]

section Graph
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem unfold_acc (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (G : SimpleGraph V)
    (hG : MaxDegreeLE G Δ) (k : ℕ) (j : ℕ) :
    ∀ (D : Finset V) (v : V), v ∉ D → residualDegree G D v ≤ Δ - 1 →
    |phi ((unfoldR G lam k j D v : ℝ) / 2 ^ k) - phi (deletionOdds G lam D v)| ≤
      (rhobQ Δ lam : ℝ) ^ j * phi lam + (1 / 2 ^ k) / Real.sqrt (RloQ Δ lam) / (gQ Δ lam) := by
  obtain ⟨hg0, -, hR0, -⟩ := params_facts Δ lam hs
  have hl : (0 : ℝ) < lam := by exact_mod_cast hs.2.1
  have g0 : (0 : ℝ) < gQ Δ lam := by exact_mod_cast hg0
  have R0 : (0 : ℝ) < RloQ Δ lam := by exact_mod_cast hR0
  have hrho : (rhobQ Δ lam : ℝ) = 1 - gQ Δ lam := by unfold gQ; push_cast; ring
  have hrho0 : (0 : ℝ) ≤ rhobQ Δ lam := by
    have := (rho2_bounds Δ lam hs).1
    unfold rhobQ; push_cast; have : (0:ℝ) < rho2Q Δ lam := by exact_mod_cast this
    linarith
  have heps0 : (0 : ℝ) ≤ (1 / 2 ^ k) / Real.sqrt (RloQ Δ lam) / (gQ Δ lam) := by positivity
  induction j with
  | zero =>
    intro D v hv _
    simp only [unfoldR, Nat.cast_zero, zero_div, phi_zero, zero_sub, abs_neg, pow_zero, one_mul]
    rw [abs_of_nonneg (phi_nonneg _)]
    have := phi_mono (odds_le Δ lam hs G hG D v hv)
    linarith
  | succ j ih =>
    intro D v hv hd
    have hrec := exact_recursion G lam hs.1 hs.2.1 hs.2.2 hG D v hv
    set L := orderedNeighbors G D v with hL
    set c : Fin L.length → ℝ := fun i =>
      (unfoldR G lam k j (childDeleted G D v i) L[i.val] : ℝ) / 2 ^ k with hc
    set Rc : Fin L.length → ℝ := fun i =>
      deletionOdds G lam (childDeleted G D v i) L[i.val] with hRc
    have hR : deletionOdds G lam D v = Gmap (lam : ℝ) Rc := hrec.1
    have hlen : L.length ≤ Δ - 1 := by rw [hL, length_eq]; exact hd
    have hcont := phi_contraction Δ lam hs L.length hlen c Rc
      (fun i => div_nonneg (Nat.cast_nonneg _) (by positivity))
      (fun i => odds_nonneg _ _ hl _ _) _
      (add_nonneg (mul_nonneg (pow_nonneg hrho0 _) (phi_nonneg _)) heps0)
      (fun i => ih _ _ (child_not_mem G D v i) (hrec.2 i))
    obtain ⟨hlo, hGc⟩ := unfold_lo Δ lam hs.2.1 G hG k j D v
    have hb := roundNode_bounds lam hs.2.1 k L.length
      (fun i => unfoldR G lam k j (childDeleted G D v i) L[i.val])
    rw [← unfold_succ] at hb
    have hsq : |phi ((unfoldR G lam k (j + 1) D v : ℝ) / 2 ^ k) - phi (Gmap (lam : ℝ) c)| ≤
        (1 / 2 ^ k) / Real.sqrt (RloQ Δ lam) :=
      (phi_lip _ _).trans (sqrt_diff _ _ _ _ R0 hGc (by positivity) hb.1 hb.2)
    rw [hR]
    have htri := abs_sub_le (phi ((unfoldR G lam k (j + 1) D v : ℝ) / 2 ^ k))
      (phi (Gmap (lam : ℝ) c)) (phi (Gmap (lam : ℝ) Rc))
    have heq : (rhobQ Δ lam : ℝ) ^ (j + 1) * phi lam +
        (1 / 2 ^ k) / Real.sqrt (RloQ Δ lam) / (gQ Δ lam) =
        (1 / 2 ^ k) / Real.sqrt (RloQ Δ lam) + (rhobQ Δ lam : ℝ) *
          ((rhobQ Δ lam : ℝ) ^ j * phi lam + (1 / 2 ^ k) / Real.sqrt (RloQ Δ lam) / (gQ Δ lam)) := by
      rw [hrho]; field_simp; ring
    rw [heq]
    linarith

end Graph

end MBAux

section Graph
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem odds_bounds (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (G : SimpleGraph V)
    (hG : MaxDegreeLE G Δ) (D : Finset V) (v : V) (hv : v ∉ D) :
    (RloQ Δ lam : ℝ) ≤ deletionOdds G lam D v ∧ deletionOdds G lam D v ≤ lam := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast hs.2.1
  refine ⟨?_, MBAux.odds_le Δ lam hs G hG D v hv⟩
  have hrec := exact_recursion G lam hs.1 hs.2.1 hs.2.2 hG D v hv
  rw [hrec.1]
  have hR : (RloQ Δ lam : ℝ) = lam / (1 + lam) ^ Δ := by unfold RloQ; push_cast; rfl
  rw [hR]
  exact MBAux.Gmap_ge Δ ((MBAux.length_eq G D v).trans_le (MBAux.resdeg_le Δ G hG D v)) _ hl _
    (fun i => MBAux.odds_nonneg _ _ hl _ _)
    (fun i => MBAux.odds_le Δ lam hs G hG _ _ (MBAux.child_not_mem G D v i))

theorem center_facts (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (G : SimpleGraph V)
    (hG : MaxDegreeLE G Δ) (D : Finset V) (v : V) (hv : v ∉ D)
    (hdeg : residualDegree G D v ≤ Δ - 1) :
    let k := kP Δ lam
    let h := hP Δ lam
    let r := unfoldR G lam k h D v
    let rs : Fin (orderedNeighbors G D v).length → ℕ := fun i =>
      unfoldR G lam k h (childDeleted G D v i) ((orderedNeighbors G D v)[i.val])
    ((RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ k ∧ (r : ℚ) / 2 ^ k ≤ lam) ∧
    (∀ i, (RloQ Δ lam / 2 : ℚ) ≤ (rs i : ℚ) / 2 ^ k ∧ (rs i : ℚ) / 2 ^ k ≤ lam) ∧
    |RstarQ lam k rs - (r : ℚ) / 2 ^ k| ≤ deltaQ Δ lam ∧
    |deletionOdds G lam D v - (r : ℝ) / 2 ^ k| ≤ deltaQ Δ lam := by
  intro k h r rs
  obtain ⟨hg0, -, hR0, -, -, hd0, hdy0, hh1, -⟩ := params_facts Δ lam hs
  obtain ⟨herr, hmesh⟩ := MBAux.params_err Δ lam hs
  have hl : (0 : ℝ) < lam := by exact_mod_cast hs.2.1
  obtain ⟨h', hh'⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩

  have hval : ∀ (D' : Finset V) (v' : V),
      (RloQ Δ lam : ℝ) / 2 ≤ (unfoldR G lam k h D' v' : ℝ) / 2 ^ k ∧
        (unfoldR G lam k h D' v' : ℝ) / 2 ^ k ≤ lam := by
    intro D' v'
    refine ⟨?_, MBAux.unfold_le lam hs.2.1 G k _ _ _⟩
    rw [hh']
    have := (MBAux.unfold_lo Δ lam hs.2.1 G hG k h' D' v').1
    linarith
  have hvalQ : ∀ (D' : Finset V) (v' : V),
      (RloQ Δ lam / 2 : ℚ) ≤ (unfoldR G lam k h D' v' : ℚ) / 2 ^ k ∧
        (unfoldR G lam k h D' v' : ℚ) / 2 ^ k ≤ lam := by
    intro D' v'
    obtain ⟨a, b⟩ := hval D' v'
    constructor
    · have : (((RloQ Δ lam / 2 : ℚ)) : ℝ) ≤ (((unfoldR G lam k h D' v' : ℚ) / 2 ^ k : ℚ) : ℝ) := by
        push_cast; exact a
      exact_mod_cast this
    · have : (((unfoldR G lam k h D' v' : ℚ) / 2 ^ k : ℚ) : ℝ) ≤ ((lam : ℚ) : ℝ) := by
        push_cast; exact b
      exact_mod_cast this

  have hacc : ∀ (D' : Finset V) (v' : V), v' ∉ D' → residualDegree G D' v' ≤ Δ - 1 →
      |phi ((unfoldR G lam k h D' v' : ℝ) / 2 ^ k) - phi (deletionOdds G lam D' v')| ≤
        deltaYQ Δ lam := fun D' v' h1 h2 =>
    (MBAux.unfold_acc Δ lam hs G hG k h D' v' h1 h2).trans herr
  have hrec := exact_recursion G lam hs.1 hs.2.1 hs.2.2 hG D v hv
  have hlen : (orderedNeighbors G D v).length ≤ Δ - 1 := by rw [MBAux.length_eq]; exact hdeg
  have hrho1 : (rhobQ Δ lam : ℝ) ≤ 1 := by
    have : (rhobQ Δ lam : ℝ) = 1 - gQ Δ lam := by unfold gQ; push_cast; ring
    rw [this]; have : (0 : ℝ) < gQ Δ lam := by exact_mod_cast hg0
    linarith
  have hdy : (deltaYQ Δ lam : ℝ) = deltaQ Δ lam / (2 * (1 + 2 * lam)) := by
    unfold deltaYQ; push_cast; ring
  have hdpos : (0 : ℝ) < deltaQ Δ lam := by exact_mod_cast hd0
  have hdypos : (0 : ℝ) < deltaYQ Δ lam := by exact_mod_cast hdy0

  have hstar : ((RstarQ lam k rs : ℚ) : ℝ) = Gmap (lam : ℝ) (fun i => (rs i : ℝ) / 2 ^ k) := by
    unfold RstarQ Gmap
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  have hcont := phi_contraction Δ lam hs _ hlen (fun i => (rs i : ℝ) / 2 ^ k)
    (fun i => deletionOdds G lam (childDeleted G D v i) ((orderedNeighbors G D v)[i.val]))
    (fun i => by positivity) (fun i => MBAux.odds_nonneg _ _ hl _ _) _ hdypos.le
    (fun i => hacc _ _ (MBAux.child_not_mem G D v i) (hrec.2 i))
  have hroot := hacc D v hv hdeg
  have hG1 : Gmap (lam : ℝ) (fun i => deletionOdds G lam (childDeleted G D v i)
      ((orderedNeighbors G D v)[i.val])) = deletionOdds G lam D v := hrec.1.symm
  rw [hG1] at hcont
  have hRb0 := MBAux.odds_nonneg G (lam : ℝ) hl D v
  have hRb1 := MBAux.odds_le Δ lam hs G hG D v hv
  obtain ⟨hr1, hr2⟩ := hval D v
  have hRlo0 : (0 : ℝ) ≤ RloQ Δ lam := by exact_mod_cast hR0.le
  refine ⟨hvalQ D v, fun i => hvalQ _ _, ?_, ?_⟩
  · have hS0 : 0 ≤ Gmap (lam : ℝ) (fun i => (rs i : ℝ) / 2 ^ k) :=
      MBAux.Gmap_nonneg _ hl.le _ fun i => by positivity
    have hS1 : Gmap (lam : ℝ) (fun i => (rs i : ℝ) / 2 ^ k) ≤ lam :=
      MBAux.Gmap_le _ hl.le _ fun i => by positivity
    have hc := MBAux.conv lam _ _ hS0 hS1 (by linarith) hr2
    have hphi : |phi (Gmap (lam : ℝ) (fun i => (rs i : ℝ) / 2 ^ k)) -
        phi ((r : ℝ) / 2 ^ k)| ≤ 2 * deltaYQ Δ lam := by
      have := abs_sub_le (phi (Gmap (lam : ℝ) (fun i => (rs i : ℝ) / 2 ^ k)))
        (phi (deletionOdds G lam D v)) (phi ((r : ℝ) / 2 ^ k))
      rw [abs_sub_comm (phi (deletionOdds G lam D v))] at this
      nlinarith
    have hreal : |((RstarQ lam k rs : ℚ) : ℝ) - (((r : ℚ) / 2 ^ k : ℚ) : ℝ)| ≤
        ((deltaQ Δ lam : ℚ) : ℝ) := by
      rw [hstar]; push_cast
      calc _ ≤ (1 + 2 * (lam : ℝ)) * |phi (Gmap (lam : ℝ) (fun i => (rs i : ℝ) / 2 ^ k)) -
            phi ((r : ℝ) / 2 ^ k)| := hc
        _ ≤ (1 + 2 * (lam : ℝ)) * (2 * deltaYQ Δ lam) :=
          mul_le_mul_of_nonneg_left hphi (by linarith)
        _ = deltaQ Δ lam := by rw [hdy]; field_simp
    have : (((RstarQ lam k rs - (r : ℚ) / 2 ^ k : ℚ)) : ℝ) = ((RstarQ lam k rs : ℚ) : ℝ) -
        (((r : ℚ) / 2 ^ k : ℚ) : ℝ) := by push_cast; ring
    rw [← this, ← Rat.cast_abs] at hreal
    exact_mod_cast hreal
  · have hc := MBAux.conv lam _ _ hRb0 hRb1 (by linarith) hr2
    rw [abs_sub_comm] at hroot
    calc _ ≤ (1 + 2 * (lam : ℝ)) * |phi (deletionOdds G lam D v) - phi ((r : ℝ) / 2 ^ k)| := hc
      _ ≤ (1 + 2 * (lam : ℝ)) * deltaYQ Δ lam := by
          exact mul_le_mul_of_nonneg_left hroot (by linarith)
      _ ≤ deltaQ Δ lam := by
          rw [hdy, mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith

theorem z_identity (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (G : SimpleGraph V)
    (hG : MaxDegreeLE G Δ) (D : Finset V) (v : V) (hv : v ∉ D) (eta : ℚ) (heta : 0 < eta) (k : ℕ)
    (r : ℕ) (hr : 0 < scaleS k r) (rs : Fin (orderedNeighbors G D v).length → ℕ)
    (hrs : ∀ i, 0 < scaleS k (rs i)) :
    zOf eta k r (deletionOdds G lam D v) =
      (c0Q eta lam k r rs : ℝ) + (c1Q eta lam k r rs : ℝ) *
        (∏ i, (1 + (xQ eta k (rs i) : ℝ) * zOf eta k (rs i)
          (deletionOdds G lam (childDeleted G D v i) ((orderedNeighbors G D v)[i.val])))⁻¹ - 1) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast hs.2.1
  have he : (0 : ℝ) < eta := by exact_mod_cast heta
  have hrec := exact_recursion G lam hs.1 hs.2.1 hs.2.2 hG D v hv
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hfac : ∀ i, (1 + deletionOdds G lam (childDeleted G D v i)
      ((orderedNeighbors G D v)[i.val]))⁻¹ =
      (2 : ℝ) ^ k / (2 ^ k + rs i) * (1 + (xQ eta k (rs i) : ℝ) * zOf eta k (rs i)
          (deletionOdds G lam (childDeleted G D v i) ((orderedNeighbors G D v)[i.val])))⁻¹ := by
    intro i
    have hS : (0 : ℝ) < scaleS k (rs i) := by exact_mod_cast hrs i
    have hR0 := MBAux.odds_nonneg G (lam : ℝ) hl (childDeleted G D v i)
      ((orderedNeighbors G D v)[i.val])
    set Ri := deletionOdds G lam (childDeleted G D v i) ((orderedNeighbors G D v)[i.val])
    have h1 : 1 + (xQ eta k (rs i) : ℝ) * zOf eta k (rs i) Ri =
        2 ^ k * (1 + Ri) / (2 ^ k + rs i) := by
      unfold xQ zOf etaDQ; push_cast; field_simp; ring
    rw [h1]; field_simp
  have hS0 : (0 : ℝ) < scaleS k r := by exact_mod_cast hr
  rw [hrec.1, Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib]
  unfold zOf c0Q c1Q etaDQ RstarQ
  push_cast
  field_simp
  ring

theorem root_identity (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (G : SimpleGraph V)
    (hG : MaxDegreeLE G Δ) (D : Finset V) (v : V) (hv : v ∉ D) (eta : ℚ) (heta : 0 < eta) (k : ℕ)
    (rs : Fin (orderedNeighbors G D v).length → ℕ) (hrs : ∀ i, 0 < scaleS k (rs i)) :
    1 / (1 + deletionOdds G lam D v) =
      1 / (1 + (lam : ℝ) * ∏ i, (1 + ((rs i : ℝ) / 2 ^ k + (etaDQ eta k (rs i) : ℝ) *
        zOf eta k (rs i) (deletionOdds G lam (childDeleted G D v i)
          ((orderedNeighbors G D v)[i.val]))))⁻¹) := by
  have he : (0 : ℝ) < eta := by exact_mod_cast heta
  have hrec := exact_recursion G lam hs.1 hs.2.1 hs.2.2 hG D v hv
  rw [hrec.1]
  congr 3
  refine Finset.prod_congr rfl fun i _ => ?_
  have hS : (0 : ℝ) < scaleS k (rs i) := by exact_mod_cast hrs i
  have hED : (etaDQ eta k (rs i) : ℝ) ≠ 0 := by unfold etaDQ; push_cast; positivity
  unfold zOf
  rw [mul_div_cancel₀ _ hED]
  ring

end Graph

end HCLS

end


