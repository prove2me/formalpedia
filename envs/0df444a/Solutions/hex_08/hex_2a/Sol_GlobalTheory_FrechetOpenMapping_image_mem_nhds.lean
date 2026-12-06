-- Prove2me | solution 1 for GlobalTheory.FrechetOpenMapping.image_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:41:34.634749+00:00
-- url     : https://prove2.me/submissions/7bec377c-68e7-4d2c-8297-aebfe3c473f6

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse
import Theorems.hex_7a.hex_a4.Thm_GlobalTheory_FrechetOpenMapping_closure_image_mem_nhds
import Theorems.hex_f6.hex_42.Thm_GlobalTheory_FrechetOpenMapping_exists_halving
import Theorems.hex_84.hex_f4.Thm_GlobalTheory_FrechetOpenMapping_sum_Ico_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped SchwartzMap Pointwise
open GlobalTheory
open GlobalTheory.FrechetOpenMapping
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
theorem solution [CompleteSpace E] [(𝓝 (0 : E)).IsCountablyGenerated] [T2Space F] [BaireSpace F]
    (T : E →L[ℂ] F) (hT : Function.Surjective T) {U₀ : Set E} (h : U₀ ∈ 𝓝 (0 : E)) :
    T '' U₀ ∈ 𝓝 (0 : F) := by
  classical
  obtain ⟨U, rfl, hU, hadd, hneg, hbas⟩ := exists_halving h
  have h0 : ∀ k, (0 : E) ∈ U k := fun k => mem_of_mem_nhds (hU k)
  have hanti : ∀ k, U (k + 1) ⊆ U k := fun k a ha => by simpa using hadd k a ha 0 (h0 _)
  have hmono : ∀ k l, k ≤ l → U l ⊆ U k := by
    intro k l hkl
    induction hkl with
    | refl => exact le_rfl
    | step _ ih => exact (hanti _).trans ih
  let V : ℕ → Set F := fun k => closure (T '' U k)
  have hVn : ∀ k, V k ∈ 𝓝 (0 : F) := fun k => closure_image_mem_nhds T hT (hU k)
  have pick : ∀ k, ∀ r ∈ V k, ∃ x ∈ U k, r - T x ∈ V (k + 1) := by
    intro k r hr
    have hnb : {w : F | r - w ∈ V (k + 1)} ∈ 𝓝 r := by
      have hc : Continuous fun w : F => r - w := continuous_const.sub continuous_id
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hVn (k + 1))
    obtain ⟨_, hw, ⟨x, hx, rfl⟩⟩ := mem_closure_iff_nhds.1 hr _ hnb
    exact ⟨x, hx, hw⟩
  refine mem_of_superset (hVn 2) fun y hy => ?_
  let step : ℕ → F → E := fun k r => if hr : r ∈ V k then Classical.choose (pick k r hr) else 0
  have hstep : ∀ k r, r ∈ V k → step k r ∈ U k ∧ r - T (step k r) ∈ V (k + 1) := by
    intro k r hr
    simp only [step, dif_pos hr]
    exact Classical.choose_spec (pick k r hr)
  let r : ℕ → F := fun n => Nat.rec y (fun n rn => rn - T (step (n + 2) rn)) n
  have hr : ∀ n, r n ∈ V (n + 2) := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih => exact (hstep _ _ ih).2
  let x : ℕ → E := fun n => step (n + 2) (r n)
  have hx : ∀ n, x n ∈ U (n + 2) := fun n => (hstep _ _ (hr n)).1
  let s : ℕ → E := fun n => ∑ j ∈ Finset.range n, x j
  have hrs : ∀ n, r n = y - T (s n) := by
    intro n
    induction n with
    | zero => simp [r, s]
    | succ n ih =>
      show r n - T (x n) = _
      rw [ih]
      simp only [s, Finset.sum_range_succ, map_add]
      abel
  have htail : ∀ n m, ∑ j ∈ Finset.Ico m (m + n), x j ∈ U (m + 1) :=
    sum_Ico_mem (U := fun k => U (k + 1)) (fun k => h0 _) (fun k => hadd (k + 1)) hx
  have hdiff : ∀ m n, m ≤ n → s n - s m ∈ U (m + 1) := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have := htail d m
    rwa [Finset.sum_Ico_eq_sub _ hmn] at this
  have hs1 : ∀ n, s n ∈ U 1 := fun n => by simpa [s] using hdiff 0 n (Nat.zero_le n)
  have hcau : CauchySeq s := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    intro N hN
    obtain ⟨k, hk⟩ := hbas N hN
    refine mem_map.2 (mem_atTop_sets.2 ⟨(k, k), fun p hp => hk ?_⟩)
    obtain ⟨hp1, hp2⟩ := hp
    show s p.2 - s p.1 ∈ U k
    rcases le_total p.1 p.2 with hle | hle
    · exact hmono k (p.1 + 1) (by simp at hp1; omega) (hdiff _ _ hle)
    · have := hneg p.2 _ (hdiff _ _ hle)
      rw [neg_sub] at this
      exact hmono k (p.2 + 1) (by simp at hp2; omega) this
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  have hzU : z ∈ closure (U 1) := mem_closure_of_tendsto hz (Eventually.of_forall hs1)
  have hz0 : z ∈ U 0 := by
    have hnb : {q : E | z - q ∈ U 1} ∈ 𝓝 z :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU 1)
    obtain ⟨q, hq, hq1⟩ := mem_closure_iff_nhds.1 hzU _ hnb
    simpa using hadd 0 _ hq _ hq1
  refine ⟨z, hz0, ?_⟩
  have h1 : Tendsto (fun n => T (s n)) atTop (𝓝 (T z)) := (T.continuous.tendsto z).comp hz
  have h2 : Tendsto r atTop (𝓝 0) := by
    intro N hN
    obtain ⟨N', ⟨hN', hN'c⟩, hN'N⟩ := (closed_nhds_basis (0 : F)).mem_iff.1 hN
    have hpre : T ⁻¹' N' ∈ 𝓝 (0 : E) :=
      T.continuous.continuousAt.preimage_mem_nhds (by simpa using hN')
    obtain ⟨k, hk⟩ := hbas _ hpre
    refine mem_map.2 (mem_atTop_sets.2 ⟨k, fun n hn => hN'N ?_⟩)
    have hsub : V (n + 2) ⊆ N' := closure_minimal (by
      rintro _ ⟨a, ha, rfl⟩
      exact hk (hmono k (n + 2) (by omega) ha)) hN'c
    exact hsub (hr n)
  have h3 : Tendsto (fun n => T (s n)) atTop (𝓝 y) := by
    have := (tendsto_const_nhds (x := y)).sub h2
    simp only [sub_zero] at this
    refine this.congr fun n => ?_
    rw [hrs n]
    abel
  exact tendsto_nhds_unique h1 h3
