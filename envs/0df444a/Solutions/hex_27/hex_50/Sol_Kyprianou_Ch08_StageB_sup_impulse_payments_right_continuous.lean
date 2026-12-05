-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_payments_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:59:08.213587+00:00
-- url     : https://prove2.me/submissions/fb496097-96a4-452d-9a5a-bd433a547fa0

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal Topology

private theorem strict_upper_attain {Ω : Type} (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (k : ℝ) (t : ℝ≥0) (ht : tauPlus X k ω ≤ (t : WithTop ℝ≥0))
    (hrc : ∀ s : ℝ≥0, ContinuousWithinAt (fun r => X r ω) (Ici s) s) :
    ∃ r : ℝ≥0, r ≤ t ∧ k ≤ X r ω := by
  let A : Set ℝ≥0 := {s | 0 < s ∧ k < X s ω}
  have hform : tauPlus X k ω = ⨅ r ∈ A, (r : WithTop ℝ≥0) := by
    apply le_antisymm
    · refine le_iInf fun r => le_iInf fun hr => sInf_le ?_
      exact ⟨r, hr.1, rfl, hr.2⟩
    · refine le_sInf ?_
      rintro _ ⟨r, hr, rfl, hkr⟩
      exact iInf_le_of_le r (iInf_le _ (show r ∈ A from ⟨hr, hkr⟩))
  have hA : A.Nonempty := by
    have hlt : (⨅ r ∈ A, (r : WithTop ℝ≥0)) < ⊤ := by
      rw [← hform]
      exact ht.trans_lt (WithTop.coe_lt_top _)
    obtain ⟨r, h⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hr, _⟩ := iInf_lt_iff.mp h
    exact ⟨r, hr⟩
  have hbd : BddBelow A := ⟨0, fun _ _ => zero_le⟩
  have htinf : ((sInf A : ℝ≥0) : WithTop ℝ≥0) = tauPlus X k ω :=
    (WithTop.coe_sInf hA hbd).trans hform.symm
  refine ⟨sInf A, WithTop.coe_le_coe.mp (htinf ▸ ht), ?_⟩
  have hh := ((hrc (sInf A)).mono (show A ⊆ Ici (sInf A) from
    fun _ hs => csInf_le hbd hs)).mem_closure (csInf_mem_closure hA hbd)
    (t := Ici k) (fun _ hs => hs.2.le)
  simpa only [isClosed_Ici.closure_eq, mem_Ici] using hh


theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x d : ℝ)
    (hd : 0 < d)
    (hrc : ∀ s : ℝ≥0, ContinuousWithinAt (fun r => X r ω) (Ici s) s)
    (hbdd : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω})
    (t : ℝ≥0) :
    ContinuousWithinAt (fun s => supImpulsePayments X x d s ω) (Ici t) t := by
  let T := fun n : ℕ => tauPlus X (x + (n : ℝ) * d) ω
  obtain ⟨B, hB⟩ := hbdd (t + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - x) / d)
  have hindex (n : ℕ) (s : ℝ≥0) (hs : s ≤ t + 1) (hn : T n ≤ (s : WithTop ℝ≥0)) :
      n ≤ N := by
    obtain ⟨r, hr, hx⟩ := strict_upper_attain X ω (x + (n : ℝ) * d) s hn hrc
    have hu := hB (show X r ω ∈ {y : ℝ | ∃ z : ℝ≥0, z ≤ t + 1 ∧ y = X z ω} from
      ⟨r, hr.trans hs, rfl⟩)
    have hlt : (n : ℝ) < (N : ℝ) := ((le_div_iff₀ hd).mpr (by linarith)).trans_lt hN
    exact_mod_cast hlt.le
  have hstable (n : ℕ) : ∀ᶠ (s : ℝ≥0) in 𝓝[Ici t] t,
      (T n ≤ (s : WithTop ℝ≥0) ↔ T n ≤ (t : WithTop ℝ≥0)) := by
    by_cases h : T n ≤ (t : WithTop ℝ≥0)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
      exact iff_of_true (h.trans (WithTop.coe_le_coe.mpr hs)) h
    · by_cases htop : T n = ⊤
      · exact Filter.Eventually.of_forall fun s => by
          simp only [htop, top_le_iff, WithTop.coe_ne_top, iff_self]
      · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp htop
        have hb' : T n = (b : WithTop ℝ≥0) := hb.symm
        have htb : t < b := by
          rw [hb', WithTop.coe_le_coe] at h
          exact lt_of_not_ge h
        have he : ∀ᶠ (s : ℝ≥0) in 𝓝[Ici t] t, s < b :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)
        filter_upwards [he] with s hs
        rw [hb', WithTop.coe_le_coe, WithTop.coe_le_coe]
        exact iff_of_false hs.not_ge htb.not_ge
  have hall : ∀ᶠ (s : ℝ≥0) in 𝓝[Ici t] t, ∀ n ∈ Iic N,
      (T n ≤ (s : WithTop ℝ≥0) ↔ T n ≤ (t : WithTop ℝ≥0)) :=
    (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => hstable n
  have hcap : ∀ᶠ (s : ℝ≥0) in 𝓝[Ici t] t, s < t + 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  change Tendsto (fun s => supImpulsePayments X x d s ω) (𝓝[Ici t] t) _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hall, hcap] with s hs hst
  unfold supImpulsePayments
  congr 1
  ext v
  constructor
  · rintro ⟨n, rfl, h0 | hn⟩
    · exact ⟨n, rfl, Or.inl h0⟩
    · exact ⟨n, rfl, Or.inr ((hs n (hindex n t le_self_add hn)).mpr hn)⟩
  · rintro ⟨n, rfl, h0 | hn⟩
    · exact ⟨n, rfl, Or.inl h0⟩
    · exact ⟨n, rfl, Or.inr ((hs n (hindex n s hst.le hn)).mp hn)⟩
