-- Prove2me | solution 1 for FullPathSCC.eq_A_9_bellman_solution
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:25:41.176152+00:00
-- url     : https://prove2.me/submissions/bc51e2b4-bdfa-47aa-b0ec-116c8b8bc487

import Mathlib
import Definitions.hex_72.hex_ea.Def_FullPathSCC_Model
import Definitions.hex_0d.hex_62.Def_FullPathSCC_Model_obj
import Definitions.hex_b0.hex_54.Def_FullPathSCC_Model_fullPathUtility
import Theorems.hex_01.hex_b4.Thm_FullPathSCC_boundedness

open FullPathSCC Model

private lemma obj_continuousOn_domain {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    (t : ℕ) (ht : t < M.N) (W : State S → ℝ)
    (hW : ∀ ϑ : S, ContinuousOn (fun z : ℝ × ℝ => W (z.1, z.2, ϑ))
      (Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar)) (ϑ : S) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => M.obj t W (z.1, z.2.1, ϑ) (z.2.2.1, z.2.2.2))
      {z | z.1 ∈ Set.Icc 0 M.Kbar ∧ z.2.1 ∈ Set.Icc 0 M.Tbar ∧ z.2.2.1 ∈ Set.Icc 0 z.1 ∧
        z.2.2.2 ∈ Set.Icc (0 : ℝ) 1} := by
  set D : Set (ℝ × ℝ × ℝ × ℝ) :=
    {z | z.1 ∈ Set.Icc 0 M.Kbar ∧ z.2.1 ∈ Set.Icc 0 M.Tbar ∧ z.2.2.1 ∈ Set.Icc 0 z.1 ∧
      z.2.2.2 ∈ Set.Icc (0 : ℝ) 1}
  unfold obj next
  have hU : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => M.U t z.2.2.1) D :=
    (hM.U_cont t ht).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.2.2.1.1, le_trans hz.2.2.1.2 hz.1.2⟩)
  have hgK : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => M.gK t z.1 z.2.1 ϑ z.2.2.1 z.2.2.2) D :=
    hM.gK_cont t ht ϑ
  have hgT : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => M.gT t z.1 z.2.1 z.2.2.2) D := by
    have hmap : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.2)) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    exact (hM.gT_cont t ht).comp hmap.continuousOn (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.2⟩)
  have hsum : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ =>
      ∑ j : S, M.p ϑ j z.2.1 *
        Real.exp (-(M.kt t) * M.β * W (M.gK t z.1 z.2.1 ϑ z.2.2.1 z.2.2.2,
          M.gT t z.1 z.2.1 z.2.2.2, j))) D := by
    apply continuousOn_finset_sum
    intro j _
    have hpj : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ => M.p ϑ j z.2.1) D :=
      (hM.p_cont ϑ j).comp (continuous_fst.comp continuous_snd).continuousOn (fun z hz => hz.2.1)
    have hpair : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ =>
        (M.gK t z.1 z.2.1 ϑ z.2.2.1 z.2.2.2, M.gT t z.1 z.2.1 z.2.2.2)) D :=
      hgK.prodMk hgT
    have hWj : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ =>
        W (M.gK t z.1 z.2.1 ϑ z.2.2.1 z.2.2.2, M.gT t z.1 z.2.1 z.2.2.2, j)) D :=
      (hW j).comp hpair (fun z hz =>
        ⟨hM.gK_mem t ht z.1 z.2.1 ϑ z.2.2.1 z.2.2.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2,
         hM.gT_mem t ht z.1 z.2.1 z.2.2.2 hz.1 hz.2.1 hz.2.2.2⟩)
    have hexp : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ =>
        Real.exp (-(M.kt t) * M.β *
          W (M.gK t z.1 z.2.1 ϑ z.2.2.1 z.2.2.2, M.gT t z.1 z.2.1 z.2.2.2, j))) D :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hWj)
    exact hpj.mul hexp
  have hsum_ne : ∀ z ∈ D,
      ∑ j : S, M.p ϑ j z.2.1 *
        Real.exp (-(M.kt t) * M.β * W (M.gK t z.1 z.2.1 ϑ z.2.2.1 z.2.2.2,
          M.gT t z.1 z.2.1 z.2.2.2, j)) ≠ 0 := by
    intro z hz
    have hex : ∃ j : S, M.p ϑ j z.2.1 ≠ 0 := by
      by_contra h
      push_neg at h
      have h0 : ∑ j : S, M.p ϑ j z.2.1 = 0 := Finset.sum_eq_zero (fun j _ => h j)
      linarith [hM.p_sum ϑ z.2.1 hz.2.1]
    rcases hex with ⟨j₀, hj₀⟩
    have hj₀_pos : 0 < M.p ϑ j₀ z.2.1 :=
      lt_of_le_of_ne (hM.p_nonneg ϑ j₀ z.2.1 hz.2.1) (Ne.symm hj₀)
    have hpos : 0 < ∑ j : S, M.p ϑ j z.2.1 *
        Real.exp (-(M.kt t) * M.β * W (M.gK t z.1 z.2.1 ϑ z.2.2.1 z.2.2.2,
          M.gT t z.1 z.2.1 z.2.2.2, j)) :=
      Finset.sum_pos'
        (fun j _ => mul_nonneg (hM.p_nonneg ϑ j z.2.1 hz.2.1) (Real.exp_pos _).le)
        ⟨j₀, Finset.mem_univ _, mul_pos hj₀_pos (Real.exp_pos _)⟩
    exact hpos.ne'
  exact hU.sub (continuousOn_const.mul (hsum.log hsum_ne))

private lemma bellman_step {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    (t : ℕ) (ht : t < M.N) (W : State S → ℝ)
    (hW : ∀ ϑ : S, ContinuousOn (fun z : ℝ × ℝ => W (z.1, z.2, ϑ))
      (Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar)) :
    ∃ (V' : State S → ℝ) (φ' : State S → ℝ × ℝ),
      (∀ ϑ : S, ContinuousOn (fun z : ℝ × ℝ => V' (z.1, z.2, ϑ))
        (Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar)) ∧
      (∀ x : State S, M.InBox x →
        IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t W x a} (V' x) ∧
        AdmissibleAction x (φ' x) ∧ M.obj t W x (φ' x) = V' x) := by
  set X : Set (ℝ × ℝ) := Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar
  set Y : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hX_comp : IsCompact X := isCompact_Icc.prod isCompact_Icc
  have hY_comp : IsCompact Y := isCompact_Icc.prod isCompact_Icc
  have hY_ne : Y.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let F : S → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ϑ p =>
    M.obj t W (p.1.1, p.1.2, ϑ) (p.2.1 * p.1.1, p.2.2)
  have hF_cont : ∀ ϑ : S, ContinuousOn (F ϑ) (X ×ˢ Y) := by
    intro ϑ
    have hmap : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (p.1.1, p.1.2, p.2.1 * p.1.1, p.2.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk
          (((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_snd)))
    refine (obj_continuousOn_domain M hM t ht W hW ϑ).comp hmap.continuousOn ?_
    intro p hp
    rcases hp with ⟨⟨hK, hT⟩, ⟨hα, hμ⟩⟩
    refine ⟨hK, hT, ⟨mul_nonneg hα.1 hK.1, ?_⟩, hμ⟩
    nlinarith [hα.2, hK.1]
  have hmax_ex : ∀ x : State S, ∃ y : ℝ × ℝ,
      M.InBox x → y ∈ Y ∧ IsMaxOn (fun y' => F x.2.2 ((x.1, x.2.1), y')) Y y := by
    intro x
    by_cases hx : M.InBox x
    · have hslice : ContinuousOn (fun y' : ℝ × ℝ => F x.2.2 ((x.1, x.2.1), y')) Y :=
        (hF_cont x.2.2).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y' hy' => ⟨⟨hx.1, hx.2⟩, hy'⟩)
      obtain ⟨y, hyY, hymax⟩ := hY_comp.exists_isMaxOn hY_ne hslice
      exact ⟨y, fun _ => ⟨hyY, hymax⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hx⟩
  choose ystar hystar using hmax_ex
  let φ' : State S → ℝ × ℝ := fun x => ((ystar x).1 * x.1, (ystar x).2)
  let V' : State S → ℝ := fun x => M.obj t W x (φ' x)
  have hreparam : ∀ (x : State S) (hx : M.InBox x) (a : ℝ × ℝ),
      AdmissibleAction x a → ∃ y ∈ Y, (y.1 * x.1, y.2) = a := by
    intro x hx a ha
    by_cases hK0 : x.1 = 0
    · refine ⟨(0, a.2), ⟨⟨le_rfl, zero_le_one⟩, ha.2⟩, ?_⟩
      have ha1 : a.1 = 0 := le_antisymm (hK0 ▸ ha.1.2) ha.1.1
      ext <;> simp [ha1]
    · have hKpos : 0 < x.1 := lt_of_le_of_ne hx.1.1 (Ne.symm hK0)
      refine ⟨(a.1 / x.1, a.2), ⟨⟨div_nonneg ha.1.1 hKpos.le, (div_le_one hKpos).mpr ha.1.2⟩, ha.2⟩, ?_⟩
      ext
      · exact div_mul_cancel₀ a.1 hK0
      · rfl
  have hprops : ∀ x : State S, M.InBox x →
      IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t W x a} (V' x) ∧
      AdmissibleAction x (φ' x) ∧ M.obj t W x (φ' x) = V' x := by
    intro x hx
    obtain ⟨hyY, hymax⟩ := hystar x hx
    have hadm : AdmissibleAction x (φ' x) := by
      refine ⟨⟨mul_nonneg hyY.1.1 hx.1.1, ?_⟩, hyY.2⟩
      nlinarith [hyY.1.2, hx.1.1]
    refine ⟨⟨⟨φ' x, hadm, rfl⟩, ?_⟩, hadm, rfl⟩
    intro r hr
    rcases hr with ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hya⟩ := hreparam x hx a ha
    have hle : F x.2.2 ((x.1, x.2.1), y) ≤ F x.2.2 ((x.1, x.2.1), ystar x) := hymax hy
    simpa [F, V', φ', hya] using hle
  have hV'_cont : ∀ ϑ : S, ContinuousOn (fun z : ℝ × ℝ => V' (z.1, z.2, ϑ)) X := by
    intro ϑ
    have huc : UniformContinuousOn (F ϑ) (X ×ˢ Y) :=
      (hX_comp.prod hY_comp).uniformContinuousOn_of_continuous (hF_cont ϑ)
    rw [Metric.continuousOn_iff]
    intro z₀ hz₀ ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, ?_⟩
    intro z hz hdist
    have hx₀ : M.InBox (z₀.1, z₀.2, ϑ) := ⟨hz₀.1, hz₀.2⟩
    have hx : M.InBox (z.1, z.2, ϑ) := ⟨hz.1, hz.2⟩
    obtain ⟨hy₀Y, hy₀max⟩ := hystar (z₀.1, z₀.2, ϑ) hx₀
    obtain ⟨hyY, hymax⟩ := hystar (z.1, z.2, ϑ) hx
    have hclose : ∀ y ∈ Y, |F ϑ (z, y) - F ϑ (z₀, y)| < ε / 2 := by
      intro y hy
      have hdp : dist (z, y) (z₀, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist
      have h := hδ_uc (z, y) ⟨hz, hy⟩ (z₀, y) ⟨hz₀, hy⟩ hdp
      rwa [Real.dist_eq] at h
    have h1 := hclose (ystar (z.1, z.2, ϑ)) hyY
    have h2 := hclose (ystar (z₀.1, z₀.2, ϑ)) hy₀Y
    have hle1 : F ϑ (z₀, ystar (z.1, z.2, ϑ)) ≤ F ϑ (z₀, ystar (z₀.1, z₀.2, ϑ)) := hy₀max hyY
    have hle2 : F ϑ (z, ystar (z₀.1, z₀.2, ϑ)) ≤ F ϑ (z, ystar (z.1, z.2, ϑ)) := hymax hy₀Y
    have hVz : V' (z.1, z.2, ϑ) = F ϑ (z, ystar (z.1, z.2, ϑ)) := rfl
    have hVz₀ : V' (z₀.1, z₀.2, ϑ) = F ϑ (z₀, ystar (z₀.1, z₀.2, ϑ)) := rfl
    rw [Real.dist_eq, hVz, hVz₀, abs_lt]
    rw [abs_lt] at h1 h2
    constructor <;> linarith
  exact ⟨V', φ', hV'_cont, hprops⟩

theorem solution {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (M : Model S) (hM : M.Standing) :
    ∃ (V : ℕ → State S → ℝ) (φ : ℕ → State S → ℝ × ℝ),
      (∀ x : State S, M.InBox x → V M.N x = M.h x.1 x.2.1 x.2.2) ∧
      (∀ t ≤ M.N, ∀ ϑ : S, ContinuousOn (fun z : ℝ × ℝ => V t (z.1, z.2, ϑ))
        (Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar)) ∧
      (∀ t < M.N, ∀ x : State S, M.InBox x →
        IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t (V (t + 1)) x a} (V t x)) ∧
      (∃ B : ℝ, ∀ t ≤ M.N, ∀ x : State S, M.InBox x → |V t x| ≤ B) ∧
      (∀ t < M.N, ∀ x : State S, M.InBox x →
        AdmissibleAction x (φ t x) ∧ M.obj t (V (t + 1)) x (φ t x) = V t x) := by
  have hind : ∀ (d : ℕ), d ≤ M.N →
      ∃ (V : ℕ → State S → ℝ) (φ : ℕ → State S → ℝ × ℝ),
        (∀ x : State S, M.InBox x → V M.N x = M.h x.1 x.2.1 x.2.2) ∧
        (∀ t, M.N - d ≤ t → t ≤ M.N → ∀ ϑ : S,
          ContinuousOn (fun z : ℝ × ℝ => V t (z.1, z.2, ϑ))
            (Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar)) ∧
        (∀ t, M.N - d ≤ t → t < M.N → ∀ x : State S, M.InBox x →
          IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t (V (t + 1)) x a} (V t x) ∧
          AdmissibleAction x (φ t x) ∧ M.obj t (V (t + 1)) x (φ t x) = V t x) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun _ x => M.h x.1 x.2.1 x.2.2, fun _ _ => (0, 0), ?_, ?_, ?_⟩
      · intro _ _; rfl
      · intro t _ _ ϑ; exact hM.h_cont ϑ
      · intro t h1 h2; omega
    | succ d ih =>
      intro hd
      obtain ⟨Vprev, φprev, hterm, hcont, hstep⟩ := ih (Nat.le_of_succ_le hd)
      set t₀ := M.N - (d + 1)
      have ht₀ : t₀ < M.N := by omega
      have hW_cont : ∀ ϑ : S, ContinuousOn (fun z : ℝ × ℝ => Vprev (t₀ + 1) (z.1, z.2, ϑ))
          (Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar) :=
        hcont (t₀ + 1) (by omega) (by omega)
      obtain ⟨V₀, φ₀, hV₀_cont, hV₀_prop⟩ := bellman_step M hM t₀ ht₀ (Vprev (t₀ + 1)) hW_cont
      let V : ℕ → State S → ℝ := fun t => if t = t₀ then V₀ else Vprev t
      let φ : ℕ → State S → ℝ × ℝ := fun t => if t = t₀ then φ₀ else φprev t
      refine ⟨V, φ, ?_, ?_, ?_⟩
      · intro x hx
        have hne : M.N ≠ t₀ := by omega
        simp [V, hne, hterm x hx]
      · intro t h1 h2 ϑ
        by_cases heq : t = t₀
        · subst heq
          simpa [V] using hV₀_cont ϑ
        · have hge : M.N - d ≤ t := by omega
          simpa [V, heq] using hcont t hge h2 ϑ
      · intro t h1 h2 x hx
        by_cases heq : t = t₀
        · subst heq
          have hne : t₀ + 1 ≠ t₀ := by omega
          simpa [V, φ, hne] using hV₀_prop x hx
        · have hge : M.N - d ≤ t := by omega
          have hne1 : t + 1 ≠ t₀ := by omega
          simpa [V, φ, heq, hne1] using hstep t hge h2 x hx
  obtain ⟨V, φ, hterm, hcont, hstep⟩ := hind M.N le_rfl
  have hcont' : ∀ t ≤ M.N, ∀ ϑ : S,
      ContinuousOn (fun z : ℝ × ℝ => V t (z.1, z.2, ϑ))
        (Set.Icc 0 M.Kbar ×ˢ Set.Icc 0 M.Tbar) :=
    fun t ht ϑ => hcont t (by omega) ht ϑ
  have hbell : ∀ t < M.N, ∀ x : State S, M.InBox x →
      IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t (V (t + 1)) x a} (V t x) :=
    fun t ht x hx => (hstep t (by omega) ht x hx).1
  have hφ : ∀ t < M.N, ∀ x : State S, M.InBox x →
      AdmissibleAction x (φ t x) ∧ M.obj t (V (t + 1)) x (φ t x) = V t x :=
    fun t ht x hx => (hstep t (by omega) ht x hx).2
  have hbdd_thm := FullPathSCC.boundedness M hM V hterm hbell
  obtain ⟨⟨B₀, hU₀, hh₀⟩, hbound⟩ := hbdd_thm
  have hB₀_nonneg : 0 ≤ B₀ := by
    obtain ⟨ϑ₀⟩ := ‹Nonempty S›
    have hx₀ : M.InBox (0, 0, ϑ₀) := ⟨⟨le_rfl, hM.Kbar_pos.le⟩, ⟨le_rfl, hM.Tbar_pos.le⟩⟩
    exact le_trans (abs_nonneg _) (hh₀ (0, 0, ϑ₀) hx₀)
  refine ⟨V, φ, hterm, hcont', hbell, ?_, hφ⟩
  refine ⟨B₀ * ((M.N : ℝ) + 1), ?_⟩
  intro t ht x hx
  have h1 := hbound B₀ hU₀ hh₀ t ht x hx
  have hsum_le : ∑ s ∈ Finset.range (M.N - t + 1), M.β ^ s ≤ (M.N : ℝ) + 1 := by
    calc ∑ s ∈ Finset.range (M.N - t + 1), M.β ^ s
        ≤ ∑ _s ∈ Finset.range (M.N - t + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun s _ => pow_le_one₀ hM.β_pos.le hM.β_lt_one.le)
      _ = ((M.N - t + 1 : ℕ) : ℝ) := by simp
      _ ≤ (M.N : ℝ) + 1 := by
          have : M.N - t + 1 ≤ M.N + 1 := by omega
          exact_mod_cast this
  exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_le hB₀_nonneg)
