-- Prove2me | Definitions.hex_da.hex_77.Def_TFIMPhaseDiagram_Classical_M11L_G_PLPF
-- name    : TFIMPhaseDiagram_Classical_M11L_G_PLPF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:32:54.399704+00:00
-- url     : https://prove2.me/theorems/da773bbe-530c-5d58-9930-82ff2a83f4fa
-- title:
--   Theorem 11 program verification, module G_PLPF
-- statement:
--   Library module `G_PLPF` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_f2.hex_60.Def_TFIMPhaseDiagram_Classical_M11L_G_MXCH
import Definitions.hex_fc.hex_0a.Def_TFIMPhaseDiagram_Classical_traceSetup
import Definitions.hex_e7.hex_aa.Def_TFIMPhaseDiagram_Classical_M11L_JNT1
import Definitions.hex_d2.hex_ab.Def_TFIMPhaseDiagram_Classical_M11L_QI1
import Definitions.hex_9c.hex_3e.Def_TFIMPhaseDiagram_Classical_M11L_QI2
import Definitions.hex_ec.hex_aa.Def_TFIMPhaseDiagram_Classical_M11L_QI3
import Definitions.hex_69.hex_cf.Def_TFIMPhaseDiagram_Classical_M11L_P16A
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP
attribute [local instance] Classical.propDecidable

def DepOn {α : Type} (S : Finset ℕ) (f : Tape → α) : Prop :=
  ∀ ω ω' : Tape, (∀ i ∈ S, ω i = ω' i) → f ω = f ω'

def extT (S : Finset ℕ) (r : S → ℝ × ℝ) : Tape := fun i => if h : i ∈ S then r ⟨i, h⟩ else 0

lemma extT_meas (S : Finset ℕ) : Measurable (extT S) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ S
  · simp only [extT, h, dite_true]; exact measurable_pi_apply _
  · simp only [extT, h, dite_false]; exact measurable_const

lemma DepOn.eq_comp {α : Type} {S : Finset ℕ} {f : Tape → α} (hf : DepOn S f) :
    f = (f ∘ extT S) ∘ (fun ω (i : S) => ω i) := by
  funext ω; apply hf; intro i hi; simp [extT, hi]

lemma DepOn.mono {α : Type} {S T : Finset ℕ} {f : Tape → α} (hf : DepOn S f) (h : S ⊆ T) : DepOn T f :=
  fun ω ω' hω => hf ω ω' (fun i hi => hω i (h hi))

lemma tape_iIndep_coords : iIndepFun (fun i (ω : Tape) => ω i) tapeLaw := by
  unfold tapeLaw
  exact iIndepFun_infinitePi (P := fun _ : ℕ => (gaussianReal 0 1).prod MatMulTimeLP.uniform01)
    (X := fun _ x => x) (fun _ => measurable_id)

lemma tape_indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (S T : Finset ℕ)
    (hST : Disjoint S T) (f : Tape → α) (g : Tape → β) (hfm : Measurable f) (hgm : Measurable g)
    (hf : DepOn S f) (hg : DepOn T g) : IndepFun f g tapeLaw := by
  have h1 := tape_iIndep_coords.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  rw [hf.eq_comp, hg.eq_comp]
  exact h1.comp (hfm.comp (extT_meas S)) (hgm.comp (extT_meas T))

lemma tape_indep_sets (S T : Finset ℕ) (hST : Disjoint S T) (E F : Set Tape) (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hEd : DepOn S (fun ω => decide (ω ∈ E)))
    (hFd : DepOn T (fun ω => decide (ω ∈ F))) : tapeLaw (E ∩ F) = tapeLaw E * tapeLaw F := by
  have hm : ∀ G : Set Tape, MeasurableSet G → Measurable (fun ω => decide (ω ∈ G)) := by
    intro G hG
    apply measurable_to_countable'
    intro b
    cases b
    · have : (fun ω => decide (ω ∈ G)) ⁻¹' {false} = Gᶜ := by ext ω; simp
      rw [this]; exact hG.compl
    · have : (fun ω => decide (ω ∈ G)) ⁻¹' {true} = G := by ext ω; simp
      rw [this]; exact hG
  have hi := tape_indep S T hST _ _ (hm E hE) (hm F hF) hEd hFd
  have := hi.measure_inter_preimage_eq_mul {true} {true} (measurableSet_singleton _) (measurableSet_singleton _)
  have e1 : (fun ω => decide (ω ∈ E)) ⁻¹' {true} = E := by ext ω; simp
  have e2 : (fun ω => decide (ω ∈ F)) ⁻¹' {true} = F := by ext ω; simp
  rw [e1, e2] at this; exact this

lemma tape_iIndep {ι : Type} (B : ι → Finset ℕ) (hB : Pairwise (fun i j => Disjoint (B i) (B j)))
    {β : ι → Type} [∀ i, MeasurableSpace (β i)] (f : ∀ i, Tape → β i) (hm : ∀ i, Measurable (f i))
    (hd : ∀ i, DepOn (B i) (f i)) : iIndepFun f tapeLaw := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on with
  | empty => intro sets _; simp
  | insert a S haS ih =>
    intro sets hsets
    rw [Finset.set_biInter_insert, Finset.prod_insert haS,
      ← ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]
    apply tape_indep_sets (B a) (S.biUnion B)
    · rw [Finset.disjoint_biUnion_right]
      intro i hi; exact hB (fun h => haS (h ▸ hi))
    · exact hm a (hsets a (Finset.mem_insert_self a S))
    · exact MeasurableSet.biInter (Finset.countable_toSet S)
        (fun i hi => hm i (hsets i (Finset.mem_insert_of_mem hi)))
    · intro ω ω' h
      simp only [Set.mem_preimage]
      rw [hd a ω ω' h]
    · intro ω ω' h
      simp only [Set.mem_iInter, Set.mem_preimage]
      congr 1
      apply propext
      constructor
      · intro H i hi; rw [← hd i ω ω' (fun j hj => h j (Finset.mem_biUnion.2 ⟨i, hi, hj⟩))]; exact H i hi
      · intro H i hi; rw [hd i ω ω' (fun j hj => h j (Finset.mem_biUnion.2 ⟨i, hi, hj⟩))]; exact H i hi

lemma meas_comp_countable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (Y : Tape → A) (hY : Measurable Y) (F : A → Tape → A) (hF : ∀ y, Measurable (F y)) :
    Measurable (fun ω => F (Y ω) ω) := by
  apply measurable_to_countable'
  intro z
  have : (fun ω => F (Y ω) ω) ⁻¹' {z} = ⋃ y, (Y ⁻¹' {y} ∩ F y ⁻¹' {z}) := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion (fun y => (hY (measurableSet_singleton y)).inter (hF y (measurableSet_singleton z)))

lemma markov_step {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (S T : Finset ℕ) (hST : Disjoint S T) (Y : Tape → A) (hY : Measurable Y) (hYd : DepOn S Y)
    (F : A → Tape → A) (hF : ∀ y, Measurable (F y)) (hFd : ∀ y, DepOn T (F y)) :
    tapeLaw.map (fun ω => F (Y ω) ω) = (tapeLaw.map Y).bind (fun y => tapeLaw.map (F y)) := by
  classical
  have hG := meas_comp_countable Y hY F hF
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply hG (measurableSet_singleton z),
    Measure.bind_apply (measurableSet_singleton z) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  have e : (fun ω => F (Y ω) ω) ⁻¹' {z} = ⋃ y ∈ (Finset.univ : Finset A), (Y ⁻¹' {y} ∩ F y ⁻¹' {z}) := by
    ext ω; simp
  rw [e, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro y _
    rw [(tape_indep S T hST Y (F y) hY (hF y) hYd (hFd y)).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton y) (measurableSet_singleton z),
      Measure.map_apply hY (measurableSet_singleton y), Measure.map_apply (hF y) (measurableSet_singleton z),
      mul_comm]
  · intro y _ y' _ hyy'
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hyy' (h1.1.symm.trans h2.1)
  · intro y _
    exact (hY (measurableSet_singleton y)).inter (hF y (measurableSet_singleton z))

lemma tape_snd_law (s : ℕ) : tapeLaw.map (fun ω : Tape => (ω s).2) = MatMulTimeLP.uniform01 := by
  have h1 : (fun ω : Tape => (ω s).2) = Prod.snd ∘ (fun ω : Tape => ω s) := rfl
  rw [h1, ← Measure.map_map measurable_snd (measurable_pi_apply s)]
  unfold tapeLaw
  rw [Measure.infinitePi_map_eval, Measure.map_snd_prod]
  simp

lemma site_prob (n : ℕ) (hn : 0 < n) (s i : ℕ) (hi : i < n) :
    tapeLaw {ω : Tape | ⌊min ((ω s).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊ = i} = ENNReal.ofReal (1 / n) := by
  set U : Set ℝ := {u | ⌊min (u * (n : ℝ)) ((n : ℝ) - 1)⌋₊ = i} with hU
  have hUm : MeasurableSet U := by
    have : Measurable (fun u : ℝ => ⌊min (u * (n : ℝ)) ((n : ℝ) - 1)⌋₊) :=
      ((measurable_id.mul_const _).min measurable_const).nat_floor
    exact this (measurableSet_singleton i)
  have e1 : {ω : Tape | ⌊min ((ω s).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊ = i} = (fun ω : Tape => (ω s).2) ⁻¹' U := rfl
  have hgm : Measurable (fun ω : Tape => (ω s).2) := measurable_snd.comp (measurable_pi_apply s)
  rw [e1, ← Measure.map_apply hgm hUm, tape_snd_law]
  unfold MatMulTimeLP.uniform01
  rw [Measure.restrict_apply hUm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hlast : i + 1 < n
  · have : U ∩ Set.Icc 0 1 = Set.Ico ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by
      ext u
      simp only [hU, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ico]
      have hi1 : ((i : ℝ) + 1) ≤ (n : ℝ) - 1 := by
        have : ((i + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n - 1)
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this; linarith
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hx : 0 ≤ min (u * n) ((n : ℝ) - 1) := le_min (by positivity) (by linarith)
        rw [Nat.floor_eq_iff hx] at h1
        obtain ⟨h1a, h1b⟩ := h1
        have ha : (i : ℝ) ≤ u * n := le_trans h1a (min_le_left _ _)
        have hb : u * n < (i : ℝ) + 1 := by
          rcases min_cases (u * (n : ℝ)) ((n : ℝ) - 1) with ⟨hm, _⟩ | ⟨hm, hm2⟩
          · rw [hm] at h1b; exact h1b
          · rw [hm] at h1b; linarith
        exact ⟨by rw [div_le_iff₀ hn']; linarith, by rw [lt_div_iff₀ hn']; linarith⟩
      · rintro ⟨h1, h2⟩
        rw [div_le_iff₀ hn'] at h1
        rw [lt_div_iff₀ hn'] at h2
        have hu0 : 0 ≤ u := by
          by_contra hc; push Not at hc
          have : u * n < 0 := mul_neg_of_neg_of_pos hc hn'
          have : (0 : ℝ) ≤ i := by positivity
          linarith
        have hm : min (u * (n : ℝ)) ((n : ℝ) - 1) = u * n := min_eq_left (by linarith)
        refine ⟨?_, hu0, ?_⟩
        · rw [hm, Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
        · by_contra hc; push Not at hc
          have : u * n > n := by nlinarith
          linarith
    rw [this, Real.volume_Ico]
    congr 1; field_simp; ring
  · have hin : i = n - 1 := by omega
    have : U ∩ Set.Icc 0 1 = Set.Icc (((n : ℝ) - 1) / n) 1 := by
      ext u
      simp only [hU, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc]
      have hic : (i : ℝ) = (n : ℝ) - 1 := by rw [hin]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hx : 0 ≤ min (u * n) ((n : ℝ) - 1) := le_min (by positivity) (by linarith)
        rw [Nat.floor_eq_iff hx] at h1
        obtain ⟨h1a, _⟩ := h1
        have ha : (i : ℝ) ≤ u * n := le_trans h1a (min_le_left _ _)
        exact ⟨by rw [div_le_iff₀ hn']; linarith, h3⟩
      · rintro ⟨h1, h3⟩
        rw [div_le_iff₀ hn'] at h1
        have hu0 : 0 ≤ u := by
          by_contra hc; push Not at hc
          have : u * n < 0 := mul_neg_of_neg_of_pos hc hn'
          linarith
        have hm : min (u * (n : ℝ)) ((n : ℝ) - 1) = (n : ℝ) - 1 := min_eq_right (by linarith)
        refine ⟨?_, hu0, h3⟩
        rw [hm, Nat.floor_eq_iff (by linarith)]; constructor <;> linarith
    rw [this, Real.volume_Icc]
    congr 1; field_simp; ring

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma seqU_congr {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (u u' : ℕ → ℝ) (k : ℕ)
    (h : ∀ i ≤ k, u i = u' i) : seqU K w u k = seqU K w u' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [seqU_eq, seqU_eq, h k le_rfl,
      cP_congr K w k (seqU K w u) (seqU K w u') (fun i hi => ih i hi (fun j hj => h j (by omega)))]

lemma dU_congr {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (u u' : ℕ → ℝ) (k : ℕ)
    (h : ∀ i ≤ k, u i = u' i) : dU K w u k = dU K w u' k := by
  unfold dU
  rw [h k le_rfl, cP_congr K w k (seqU K w u) (seqU K w u')
    (fun i hi => seqU_congr K w u u' i (fun j hj => h j (by omega)))]

lemma decide_dU {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (k : ℕ) :
    decide (dU K w u k < 0) = seqU K w u k := by
  rw [seqU_eq]; rfl

lemma decide_spv (d : ℝ) : decide (spv d < 0) = decide (d < 0) := by
  unfold spv; split_ifs with h <;> simp [h]

lemma tauP_lt (M k : ℕ) (hk : k < M) : tauP M k < T9 M := by
  unfold tauP T9 T8
  split_ifs with h0 <;> omega

section Win
variable (n : ℕ) (inpf : ℕ → ℝ)

lemma uT_succ (t j : ℕ) : uT n inpf t (j + 1) = uT n inpf t j + (1 + Tbody n inpf) := by
  unfold uT; ring

lemma sT_read_lt (t j k : ℕ) (hk : k < Mv n inpf) :
    sT n inpf t j + tauP (Mv n inpf) k < uT n inpf t (j + 1) := by
  have := tauP_lt (Mv n inpf) k hk
  rw [uT_succ]; unfold sT Tbody
  nlinarith

lemma uT_lt_sT (t j : ℕ) : uT n inpf t j < sT n inpf t j := by unfold sT; omega

lemma t_le_uT (t j : ℕ) : t ≤ uT n inpf t j := by unfold uT; omega

lemma uT_mono (t : ℕ) {j j' : ℕ} (h : j ≤ j') : uT n inpf t j ≤ uT n inpf t j' := by
  unfold uT; have := Nat.mul_le_mul_right (1 + Tbody n inpf) h; omega

lemma uT_fin_le (t : ℕ) : uT n inpf t (n + TTv n inpf) ≤ t + Tch n inpf := by
  unfold uT Tch; omega

lemma chX_window (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (X0 : ℕ → ℕ → ℝ) (ω ω' : Tape) :
    ∀ j, (∀ s, t ≤ s → s < uT n inpf t j → ω s = ω' s) →
      ∀ a k, k < Mv n inpf → chX n inpf cfa sc ω t X0 j a k = chX n inpf cfa sc ω' t X0 j a k := by
  intro j
  induction j with
  | zero => intro _ a k _; rfl
  | succ j ih =>
    intro hω a k hk
    have hω' : ∀ s, t ≤ s → s < uT n inpf t j → ω s = ω' s :=
      fun s h1 h2 => hω s h1 (lt_of_lt_of_le h2 (uT_mono n inpf t (by omega)))
    have hsite : siteOf n inpf ω t j = siteOf n inpf ω' t j := by
      unfold siteOf
      rw [hω (uT n inpf t j) (t_le_uT n inpf t j) (by rw [uT_succ]; omega)]
    have hwv : M11.wv n inpf (chX n inpf cfa sc ω t X0 j) (siteOf n inpf ω t j) (suv n sc j) =
        M11.wv n inpf (chX n inpf cfa sc ω' t X0 j) (siteOf n inpf ω t j) (suv n sc j) := by
      funext k'
      unfold M11.wv fld
      have e := fun a => ih hω' a k' k'.isLt
      simp only [e]
    simp only [chX]
    rw [hsite]
    rw [hsite] at hwv
    split_ifs with ha
    · rw [hwv]
      congr 1
      apply dU_congr
      intro i hi
      unfold uOf
      rw [hω _ (le_trans (t_le_uT n inpf t j) (le_trans (uT_lt_sT n inpf t j).le (Nat.le_add_right _ _)))
        (sT_read_lt n inpf t j i (by omega))]
    · exact ih hω' a k hk

lemma chX_pm (cfa : ℕ → ℝ) (sc : ℝ) (ω : Tape) (t : ℕ) (X0 : ℕ → ℕ → ℝ) :
    ∀ j a, a < n → a < j → ∀ k, chX n inpf cfa sc ω t X0 j a k = 1 ∨ chX n inpf cfa sc ω t X0 j a k = -1 := by
  intro j
  induction j with
  | zero => intro a _ h; omega
  | succ j ih =>
    intro a han haj k
    simp only [chX]
    split_ifs with hs
    · unfold spv; split_ifs <;> simp
    · apply ih a han _ k
      by_contra hc
      have : a = j := by omega
      apply hs
      unfold siteOf
      rw [if_pos (by omega)]
      exact this

end Win

lemma pm_spin (x : ℝ) (h : x = 1 ∨ x = -1) : x = spin (decide (x < 0)) := by
  rcases h with h | h <;> subst h <;> norm_num [spin]

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical

section Tilt
variable {M : ℕ}

lemma compat_fin (a : Fin M → ℝ) (s : Spins M) : compatible (fun k => Field.finite (a k)) s :=
  fun _ => trivial

lemma spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

lemma pcw_shift (η : ℝ) (p : Bool) (a c : Fin M → ℝ) (s : Spins M) :
    pathCycleWeight η p (fun k => Field.finite (a k + c k)) s =
      pathCycleWeight η p (fun k => Field.finite (a k)) s * Real.exp (∑ k, c k * spin (s k)) := by
  have hf : ∀ (b : Fin M → ℝ), fieldEnergy (fun k => Field.finite (b k)) s = ∑ k, b k * spin (s k) := by
    intro b; rfl
  unfold pathCycleWeight cycleWeight cycleEnergy
  rw [if_pos (compat_fin _ s), if_pos (compat_fin _ s), if_pos (compat_fin _ s), if_pos (compat_fin _ s),
    hf, hf]
  have e : ∑ k, (a k + c k) * spin (s k) = ∑ k, a k * spin (s k) + ∑ k, c k * spin (s k) := by
    rw [← Finset.sum_add_distrib]; congr 1; funext k; ring
  rw [e]
  split_ifs
  · rw [Real.exp_add]; ring
  · rw [← add_assoc, Real.exp_add]

lemma zcb_nonneg (p : Bool) (s : Spins M) : 0 ≤ zeroCycleBase p s := by
  unfold zeroCycleBase
  split_ifs
  · apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg; intro u _; apply Finset.sum_nonneg; intro r _; split_ifs <;> norm_num
  · apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg; intro u _; split_ifs <;> norm_num

lemma pcw_nonneg_d (η : ℝ) (p : Bool) (a : Fin M → ℝ) (s : Spins M) :
    0 ≤ pathCycleWeight η p (fun k => Field.finite (a k)) s := by
  unfold pathCycleWeight cycleWeight
  rw [if_pos (compat_fin _ s), if_pos (compat_fin _ s)]
  split_ifs
  · exact mul_nonneg (zcb_nonneg p s) (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

lemma pcw_sum_pos (hM : 1 ≤ M) (η : ℝ) (p : Bool) (a : Fin M → ℝ) :
    0 < ∑ s, pathCycleWeight η p (fun k => Field.finite (a k)) s := by
  classical
  
  let s0 : Spins M := if p then oneJump false ⟨0, by omega⟩ else fun _ => false
  apply Finset.sum_pos' (fun s _ => pcw_nonneg_d η p a s) ⟨s0, Finset.mem_univ _, ?_⟩
  unfold pathCycleWeight cycleWeight
  rw [if_pos (compat_fin _ s0), if_pos (compat_fin _ s0)]
  split_ifs with hη
  · apply mul_pos _ (Real.exp_pos _)
    unfold zeroCycleBase
    cases p
    · simp only [Bool.false_eq_true, if_false]
      apply div_pos _ (by norm_num)
      have h1 : (if s0 = fun _ => false then (1 : ℝ) else 0) ≤ ∑ u : Bool, if s0 = fun _ => u then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun u : Bool => if s0 = fun _ => u then (1 : ℝ) else 0)
          (fun u _ => by split_ifs <;> norm_num) (Finset.mem_univ false)
      have h2 : s0 = fun _ => false := by simp [s0]
      rw [if_pos h2] at h1; linarith
    · simp only [if_true]
      apply div_pos _ (by positivity)
      have h2 : s0 = oneJump false ⟨0, by omega⟩ := by simp [s0]
      have h1 : (if s0 = oneJump false ⟨0, by omega⟩ then (1 : ℝ) else 0) ≤
          ∑ r : Fin M, if s0 = oneJump false r then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun r : Fin M => if s0 = oneJump false r then (1 : ℝ) else 0)
          (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
      have h3 : (∑ r : Fin M, if s0 = oneJump false r then (1 : ℝ) else 0) ≤
          ∑ u : Bool, ∑ r : Fin M, if s0 = oneJump u r then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun u : Bool => ∑ r : Fin M, if s0 = oneJump u r then (1 : ℝ) else 0)
          (fun u _ => Finset.sum_nonneg (fun r _ => by split_ifs <;> norm_num)) (Finset.mem_univ false)
      rw [if_pos h2] at h1; linarith
  · exact Real.exp_pos _

lemma valid_parity_d (hM : 1 ≤ M) (η : ℝ) (hη : 0 ≤ η) (p : Bool) (a : Fin M → ℝ) :
    ValidCycle (CycleParameters.parity η p) (fun k => Field.finite (a k)) :=
  ⟨hη, pcw_sum_pos hM η p a⟩

lemma finiteLaw_singleton {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : A → ℝ) (v : A) : finiteLaw p {v} = ENNReal.ofReal (p v) := by
  classical
  unfold finiteLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff,
    Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ v]; simp

lemma lintegral_finiteLaw {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : A → ℝ) (f : A → ℝ≥0∞) : ∫⁻ x, f x ∂(finiteLaw p) = ∑ x, ENNReal.ofReal (p x) * f x := by
  unfold finiteLaw
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro x _
  rw [lintegral_smul_measure, lintegral_dirac]; rfl

lemma tilt_spec (hM : 1 ≤ M) (η : ℝ) (p : Bool) (a c : Fin M → ℝ) (C : ℝ) (V : Spins M → ℝ)
    (hV : ∀ v, V v = C + ∑ k, c k * spin (v k)) :
    tilt (specLaw (CycleParameters.parity η p) (fun k => Field.finite (a k))) V =
      specLaw (CycleParameters.parity η p) (fun k => Field.finite (a k + c k)) := by
  classical
  set W : Spins M → ℝ := fun s => pathCycleWeight η p (fun k => Field.finite (a k)) s with hW
  set E : Spins M → ℝ := fun s => Real.exp (∑ k, c k * spin (s k)) with hE
  have hW0 : ∀ s, 0 ≤ W s := fun s => pcw_nonneg_d η p a s
  have hSW : 0 < ∑ s, W s := pcw_sum_pos hM η p a
  have hE0 : ∀ s, 0 < E s := fun s => Real.exp_pos _
  have hW' : ∀ s, pathCycleWeight η p (fun k => Field.finite (a k + c k)) s = W s * E s :=
    fun s => pcw_shift η p a c s
  have hSW' : 0 < ∑ s, W s * E s := by
    rcases (Finset.sum_nonneg (fun s _ => mul_nonneg (hW0 s) (hE0 s).le) :
        (0:ℝ) ≤ ∑ s, W s * E s).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (hW0 s) (hE0 s).le)).1 h.symm
      have : ∑ s, W s = 0 := Finset.sum_eq_zero (fun s hs => by
        rcases mul_eq_zero.1 (h0 s hs) with h1 | h1
        · exact h1
        · exact absurd h1 (hE0 s).ne')
      linarith
  have hspec : specLaw (CycleParameters.parity η p) (fun k => Field.finite (a k)) =
      finiteLaw (fun s => W s / ∑ x, W x) := rfl
  have hspec' : specLaw (CycleParameters.parity η p) (fun k => Field.finite (a k + c k)) =
      finiteLaw (fun s => W s * E s / ∑ x, W x * E x) := by
    unfold specLaw specProb normalize specWeight
    congr 1; funext s; simp only [hW']
  have hVe : ∀ v, Real.exp (V v) = Real.exp C * E v := fun v => by rw [hV, Real.exp_add]
  rw [hspec, hspec']
  apply Measure.ext_of_singleton
  intro v
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ (measurableSet_singleton v), lintegral_singleton,
    lintegral_finiteLaw, finiteLaw_singleton, finiteLaw_singleton, smul_eq_mul]
  have hnn : ∀ x, 0 ≤ W x / ∑ y, W y := fun x => div_nonneg (hW0 x) hSW.le
  have hsum : ∑ x, ENNReal.ofReal (W x / ∑ y, W y) * ENNReal.ofReal (Real.exp (V x)) =
      ENNReal.ofReal (Real.exp C / (∑ y, W y) * ∑ x, W x * E x) := by
    have hx : ∀ x, ENNReal.ofReal (W x / ∑ y, W y) * ENNReal.ofReal (Real.exp (V x)) =
        ENNReal.ofReal (W x / (∑ y, W y) * Real.exp (V x)) := fun x => (ENNReal.ofReal_mul (hnn x)).symm
    rw [Finset.sum_congr rfl (fun x _ => hx x),
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hnn x) (Real.exp_pos _).le)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [hVe]; field_simp
  have hpos : 0 < Real.exp C / (∑ y, W y) * ∑ x, W x * E x := by positivity
  rw [hsum, ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hVe]
  field_simp

lemma inter_split {n M : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (y : Fin n → Spins M) (i : Fin n) :
    ∃ C : ℝ, ∀ v : Spins M, cycleInteraction J (Function.update y i v) =
      C + ∑ k, ((1 / (M : ℝ)) * (∑ b, J i b * spin (y b k) - J i i * spin (y i k))) * spin (v k) := by
  classical
  set D1 : ℝ := ∑ a ∈ ({i}ᶜ : Finset (Fin n)), ∑ b ∈ ({i}ᶜ : Finset (Fin n)),
    J a b * ∑ k, spin (y a k) * spin (y b k) with hD1
  refine ⟨(1 / (2 * (M : ℝ))) * (J i i * M + D1), ?_⟩
  intro v
  unfold cycleInteraction
  set s := Function.update y i v with hs
  have hsi : s i = v := by rw [hs]; exact Function.update_self i v y
  have hsa : ∀ a ∈ ({i}ᶜ : Finset (Fin n)), s a = y a := by
    intro a ha
    rw [hs]; apply Function.update_of_ne
    simpa using ha
  have hJs : ∀ a b, J a b = J b a := fun a b => by
    have := congrFun (congrFun hJ b) a; simpa [Matrix.transpose_apply] using this
  have e1 : ∀ a, ∑ b, J a b * ∑ k, spin (s a k) * spin (s b k) =
      J a i * ∑ k, spin (s a k) * spin (v k) + ∑ b ∈ ({i}ᶜ : Finset (Fin n)), J a b * ∑ k, spin (s a k) * spin (y b k) := by
    intro a
    rw [Fintype.sum_eq_add_sum_compl i, hsi]
    congr 1
    apply Finset.sum_congr rfl; intro b hb; rw [hsa b hb]
  have e2 : ∑ a, ∑ b, J a b * ∑ k, spin (s a k) * spin (s b k) =
      J i i * M + 2 * ∑ b ∈ ({i}ᶜ : Finset (Fin n)), J i b * ∑ k, spin (v k) * spin (y b k) + D1 := by
    rw [Fintype.sum_eq_add_sum_compl i, e1 i, hsi]
    have hii : ∑ k, spin (v k) * spin (v k) = (M : ℝ) := by
      simp only [spin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hii]
    have e3 : ∑ a ∈ ({i}ᶜ : Finset (Fin n)), ∑ b, J a b * ∑ k, spin (s a k) * spin (s b k) =
        ∑ b ∈ ({i}ᶜ : Finset (Fin n)), J i b * ∑ k, spin (v k) * spin (y b k) + D1 := by
      rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, hD1]
      congr 1
      · apply Finset.sum_congr rfl; intro a ha
        rw [hsa a ha, hJs a i]; congr 1
        apply Finset.sum_congr rfl; intro k _; ring
      · apply Finset.sum_congr rfl; intro a ha
        rw [hsa a ha]
    rw [e3]; ring
  rw [e2]
  have e4 : ∑ b ∈ ({i}ᶜ : Finset (Fin n)), J i b * ∑ k, spin (v k) * spin (y b k) =
      ∑ k, (∑ b, J i b * spin (y b k) - J i i * spin (y i k)) * spin (v k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Fintype.sum_eq_add_sum_compl i (fun b => J i b * spin (y b k))]
    rw [add_sub_cancel_left, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _; ring
  rw [e4]
  have e5 : ∑ k, ((1 / (M : ℝ)) * (∑ b, J i b * spin (y b k) - J i i * spin (y i k))) * spin (v k) =
      (1 / (M : ℝ)) * ∑ k, (∑ b, J i b * spin (y b k) - J i i * spin (y i k)) * spin (v k) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [e5]; ring

end Tilt

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Law
variable (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ)

def Xs (y : Fin n → Spins (Mv n inpf)) : ℕ → ℕ → ℝ :=
  fun a k => if h : a < n ∧ k < Mv n inpf then spin (y ⟨a, h.1⟩ ⟨k, h.2⟩) else 0

def Ych (j : ℕ) (ω : Tape) : Fin n → Spins (Mv n inpf) :=
  fun i k => decide (chX n inpf cfa sc ω t (fun _ _ => 0) j i.val k.val < 0)

lemma siteOf_lt_d (hn : 0 < n) (ω : Tape) (j : ℕ) : siteOf n inpf ω t j < n := by
  unfold siteOf
  split_ifs with h
  · exact h
  · have h1 : ⌊min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊ ≤ ⌊(n : ℝ) - 1⌋₊ :=
      Nat.floor_le_floor (min_le_right _ _)
    have h2 : ⌊(n : ℝ) - 1⌋₊ = n - 1 := by
      rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring]
      exact Nat.floor_natCast _
    omega

def siteF (hn : 0 < n) (j : ℕ) (ω : Tape) : Fin n := ⟨siteOf n inpf ω t j, siteOf_lt_d n inpf t hn ω j⟩

def Fst (hn : 0 < n) (j : ℕ) (y : Fin n → Spins (Mv n inpf)) (ω : Tape) : Fin n → Spins (Mv n inpf) :=
  Function.update y (siteF n inpf t hn j ω)
    (sOut (cyc n inpf cfa (siteF n inpf t hn j ω)) (M11.wv n inpf (Xs n inpf y) (siteF n inpf t hn j ω) (suv n sc j))
      (sT n inpf t j) ω)

lemma fld_zero (X : ℕ → ℕ → ℝ) (i k : ℕ) : fld n inpf X i k 0 = hmv n inpf i := by
  unfold fld; simp

lemma fld_congr (X X' : ℕ → ℕ → ℝ) (i k : ℕ) (su : ℝ) (hi : i < n) (h : ∀ b < n, X b k = X' b k) :
    fld n inpf X i k su = fld n inpf X' i k su := by
  unfold fld
  rw [h i hi, Finset.sum_congr rfl (fun b hb => by rw [h b (Finset.mem_range.1 hb)])]

lemma wv_chX (hn : 0 < n) (ω : Tape) (j : ℕ) (i : ℕ) (hi : i < n) :
    M11.wv n inpf (chX n inpf cfa sc ω t (fun _ _ => 0) j) i (suv n sc j) =
      M11.wv n inpf (Xs n inpf (Ych n inpf cfa sc t j ω)) i (suv n sc j) := by
  funext k
  unfold M11.wv
  congr 1
  by_cases hj : j < n
  · unfold suv; rw [if_pos hj, fld_zero, fld_zero]
  · apply fld_congr n inpf _ _ _ _ _ hi
    intro b hb
    unfold Xs Ych
    rw [dif_pos ⟨hb, k.isLt⟩]
    exact pm_spin _ (chX_pm n inpf cfa sc ω t _ j b hb (by omega) k)

lemma Y_step (hn : 0 < n) (j : ℕ) (ω : Tape) :
    Ych n inpf cfa sc t (j + 1) ω = Fst n inpf cfa sc t hn j (Ych n inpf cfa sc t j ω) ω := by
  funext i k
  unfold Fst
  by_cases hs : i = siteF n inpf t hn j ω
  · subst hs
    rw [Function.update_self]
    unfold Ych
    simp only [chX, siteF, if_true]
    rw [decide_spv, decide_dU, wv_chX n inpf cfa sc t hn ω j _ (siteOf_lt_d n inpf t hn ω j)]
    rfl
  · rw [Function.update_of_ne hs]
    unfold Ych
    have hne : (i : ℕ) ≠ siteOf n inpf ω t j := fun h => hs (Fin.ext h)
    simp only [chX, hne, if_false]

lemma sOut_dep {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (t0 : ℕ) (ω ω' : Tape)
    (h : ∀ k < M, ω (t0 + tauP M k) = ω' (t0 + tauP M k)) : sOut K w t0 ω = sOut K w t0 ω' := by
  funext k
  unfold sOut
  apply seqU_congr
  intro i hi
  unfold uOf
  rw [h i (by omega)]

lemma siteOf_meas (j : ℕ) : Measurable (fun ω : Tape => siteOf n inpf ω t j) := by
  unfold siteOf
  by_cases hj : j < n
  · simp only [hj, if_true]; exact measurable_const
  · simp only [hj, if_false]
    exact (((measurable_snd.comp (measurable_pi_apply _)).mul_const _).min measurable_const).nat_floor

lemma siteF_meas (hn : 0 < n) (j : ℕ) : Measurable (siteF n inpf t hn j) := by
  apply measurable_to_countable'
  intro i
  have : siteF n inpf t hn j ⁻¹' {i} = (fun ω : Tape => siteOf n inpf ω t j) ⁻¹' {i.val} := by
    ext ω; simp [siteF, Fin.ext_iff]
  rw [this]; exact siteOf_meas n inpf t j (measurableSet_singleton _)

lemma Fst_meas (hn : 0 < n) (j : ℕ) (y : Fin n → Spins (Mv n inpf)) : Measurable (Fst n inpf cfa sc t hn j y) := by
  have e : Fst n inpf cfa sc t hn j y = (fun p : Fin n × (Fin n → Spins (Mv n inpf)) => Function.update y p.1 (p.2 p.1)) ∘
      (fun ω => (siteF n inpf t hn j ω, fun i : Fin n =>
        sOut (cyc n inpf cfa i) (M11.wv n inpf (Xs n inpf y) i (suv n sc j)) (sT n inpf t j) ω)) := rfl
  rw [e]
  exact (measurable_of_countable _).comp ((siteF_meas n inpf t hn j).prodMk
    (measurable_pi_lambda _ (fun i => sOut_meas _ _ _)))

lemma Ych_meas (hn : 0 < n) : ∀ j, Measurable (Ych n inpf cfa sc t j) := by
  intro j
  induction j with
  | zero =>
    have : Ych n inpf cfa sc t 0 = fun _ => fun _ _ => decide ((0 : ℝ) < 0) := rfl
    rw [this]; exact measurable_const
  | succ j ih =>
    have : Ych n inpf cfa sc t (j + 1) = fun ω => Fst n inpf cfa sc t hn j (Ych n inpf cfa sc t j ω) ω := by
      funext ω; exact Y_step n inpf cfa sc t hn j ω
    rw [this]
    exact meas_comp_countable _ ih _ (fun y => Fst_meas n inpf cfa sc t hn j y)

lemma Ych_dep (j : ℕ) : DepOn (Finset.range (uT n inpf t j)) (Ych n inpf cfa sc t j) := by
  intro ω ω' h
  funext i k
  unfold Ych
  rw [chX_window n inpf cfa sc t _ ω ω' j (fun s _ hs => h s (Finset.mem_range.2 hs)) i k k.isLt]

lemma Fst_dep (hn : 0 < n) (j : ℕ) (y : Fin n → Spins (Mv n inpf)) :
    DepOn (Finset.Ico (uT n inpf t j) (uT n inpf t (j + 1))) (Fst n inpf cfa sc t hn j y) := by
  intro ω ω' h
  have hs : siteF n inpf t hn j ω = siteF n inpf t hn j ω' := by
    apply Fin.ext
    simp only [siteF, siteOf]
    rw [h (uT n inpf t j) (Finset.mem_Ico.2 ⟨le_rfl, by rw [uT_succ]; omega⟩)]
  unfold Fst
  rw [hs, sOut_dep _ _ _ ω ω']
  intro k hk
  apply h
  rw [Finset.mem_Ico]
  exact ⟨le_trans (uT_lt_sT n inpf t j).le (Nat.le_add_right _ _), sT_read_lt n inpf t j k hk⟩

end Law

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Law2
variable (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ)

lemma Mv_ge3 : 3 ≤ Mv n inpf := by unfold Mv; omega

lemma cyc_valid (i : ℕ) (a : Fin (Mv n inpf) → ℝ) :
    ValidCycle (cyc n inpf cfa i) (fun k => Field.finite (a k)) :=
  valid_parity_d (by have := Mv_ge3 n inpf; omega) _ (abs_nonneg _) _ a

lemma meas_any {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (s : Set A) :
    MeasurableSet s := (Set.to_countable s).measurableSet

lemma Fst_prob (hn : 0 < n) (j : ℕ) (hj : n ≤ j) (y z : Fin n → Spins (Mv n inpf)) :
    tapeLaw (Fst n inpf cfa sc t hn j y ⁻¹' {z}) =
      ∑ i : Fin n, ENNReal.ofReal (1 / n) *
        specLaw (cyc n inpf cfa i) (M11.wv n inpf (Xs n inpf y) i sc) (Function.update y i ⁻¹' {z}) := by
  classical
  have hsu : suv n sc j = sc := by unfold suv; rw [if_neg (by omega)]
  set S : Fin n → Tape → Spins (Mv n inpf) := fun i ω =>
    sOut (cyc n inpf cfa i) (M11.wv n inpf (Xs n inpf y) i sc) (sT n inpf t j) ω with hS
  have e : Fst n inpf cfa sc t hn j y ⁻¹' {z} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), ({ω | siteF n inpf t hn j ω = i} ∩ S i ⁻¹' (Function.update y i ⁻¹' {z})) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fst, hsu, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Finset.mem_univ, exists_true_left, hS]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨i, hi, h⟩; rw [hi]; exact h
  rw [e, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro i _
    rw [tape_indep_sets {uT n inpf t j} (Finset.Ico (uT n inpf t j + 1) (uT n inpf t (j + 1)))]
    · congr 1
      · have e2 : {ω : Tape | siteF n inpf t hn j ω = i} =
            {ω : Tape | ⌊min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊ = i.val} := by
          ext ω; simp [siteF, siteOf, Fin.ext_iff, if_neg (show ¬ j < n by omega)]
        rw [e2, site_prob n hn _ i.val i.isLt]
      · rw [← Measure.map_apply (sOut_meas _ _ _) (meas_any _)]
        rw [S_law (cyc n inpf cfa i) (M11.wv n inpf (Xs n inpf y) i sc) (Mv_ge3 n inpf)
          (cyc_valid n inpf cfa i (fun k => fld n inpf (Xs n inpf y) i k.val sc)) (sT n inpf t j)]
    · simp
    · exact siteF_meas n inpf t hn j (measurableSet_singleton i)
    · exact sOut_meas _ _ _ (meas_any (Function.update y i ⁻¹' {z}))
    · intro ω ω' h
      have : ω (uT n inpf t j) = ω' (uT n inpf t j) := h _ (Finset.mem_singleton_self _)
      have hs : siteF n inpf t hn j ω = siteF n inpf t hn j ω' := Fin.ext (by simp only [siteF, siteOf, this])
      rw [decide_eq_decide]
      simp only [Set.mem_ofPred_eq, hs]
    · intro ω ω' h
      simp only [Set.mem_preimage, hS]
      rw [sOut_dep _ _ _ ω ω']
      intro k hk
      apply h
      rw [Finset.mem_Ico]
      exact ⟨by have := uT_lt_sT n inpf t j; omega, sT_read_lt n inpf t j k hk⟩
  · intro i _ i' _ hii'
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hii' (h1.symm.trans h2)
  · intro i _
    exact (siteF_meas n inpf t hn j (measurableSet_singleton i)).inter
      (sOut_meas _ _ _ (meas_any (Function.update y i ⁻¹' {z})))

end Law2

section Law3
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)
  (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ)

lemma Jf_inp (i j : Fin n) : Jf n (inp J h η ε δ q) i.val j.val = J i j := by
  unfold Jf; exact inp_J J h η ε δ q i.val j.val i.isLt j.isLt

lemma condLaw_eq (hJ : J.IsSymm) (y : Fin n → Spins (Mv n (inp J h η ε δ q))) (i : Fin n) :
    conditionalLaw (fun i : Fin n => specLaw (cyc n (inp J h η ε δ q) cfa i.val)
        (fun _ => Field.finite (hmv n (inp J h η ε δ q) i.val)))
      (fun s => sc * cycleInteraction J s) y i =
    specLaw (cyc n (inp J h η ε δ q) cfa i.val) (M11.wv n (inp J h η ε δ q) (Xs n (inp J h η ε δ q) y) i.val sc) := by
  obtain ⟨C, hC⟩ := inter_split J hJ y i
  set c : Fin (Mv n (inp J h η ε δ q)) → ℝ := fun k => sc * ((1 / (Mv n (inp J h η ε δ q) : ℝ)) * (∑ b, J i b * spin (y b k) - J i i * spin (y i k))) with hc
  have hV : ∀ v : Spins (Mv n (inp J h η ε δ q)), sc * cycleInteraction J (Function.update y i v) = sc * C + ∑ k, c k * spin (v k) := by
    intro v
    rw [hC v, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _; simp only [hc]; ring
  have ht := tilt_spec (M := Mv n (inp J h η ε δ q)) (by have := Mv_ge3 n (inp J h η ε δ q); omega) |ef n (inp J h η ε δ q) i.val| (decide (cfa i.val = 1))
    (fun _ => hmv n (inp J h η ε δ q) i.val) c (sc * C) (fun v => sc * cycleInteraction J (Function.update y i v)) hV
  unfold conditionalLaw
  show tilt (specLaw (CycleParameters.parity |ef n (inp J h η ε δ q) i.val| (decide (cfa i.val = 1)))
    (fun _ => Field.finite (hmv n (inp J h η ε δ q) i.val))) (fun v => sc * cycleInteraction J (Function.update y i v)) = _
  refine ht.trans ?_
  unfold cyc M11.wv
  congr 1
  funext k
  congr 1
  unfold fld
  have e1 : ∑ b ∈ Finset.range n, Jf n (inp J h η ε δ q) i.val b * Xs n (inp J h η ε δ q) y b k.val = ∑ b : Fin n, J i b * spin (y b k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => Jf n (inp J h η ε δ q) i.val b * Xs n (inp J h η ε δ q) y b k.val) n]
    apply Finset.sum_congr rfl; intro b _
    rw [Jf_inp]
    unfold Xs; rw [dif_pos ⟨b.isLt, k.isLt⟩]
  have e2 : Jf n (inp J h η ε δ q) i.val i.val * Xs n (inp J h η ε δ q) y i.val k.val = J i i * spin (y i k) := by
    rw [Jf_inp]; unfold Xs; rw [dif_pos ⟨i.isLt, k.isLt⟩]
  rw [e1, e2]
  simp only [hc]; ring

lemma law_step (hn : 0 < n) (hJ : J.IsSymm) (j : ℕ) (hj : n ≤ j) :
    tapeLaw.map (Ych n (inp J h η ε δ q) cfa sc t (j + 1)) =
      glauberStep (fun i : Fin n => specLaw (cyc n (inp J h η ε δ q) cfa i.val)
          (fun _ => Field.finite (hmv n (inp J h η ε δ q) i.val)))
        (fun s => sc * cycleInteraction J s) (tapeLaw.map (Ych n (inp J h η ε δ q) cfa sc t j)) := by
  classical
  set inpf := inp J h η ε δ q with hinpf
  have e : Ych n inpf cfa sc t (j + 1) = fun ω => Fst n inpf cfa sc t hn j (Ych n inpf cfa sc t j ω) ω := by
    funext ω; exact Y_step n inpf cfa sc t hn j ω
  rw [e, markov_step (Finset.range (uT n inpf t j)) (Finset.Ico (uT n inpf t j) (uT n inpf t (j + 1)))
    (by rw [Finset.disjoint_left]; intro a ha hb; simp at ha hb; omega)
    _ (Ych_meas n inpf cfa sc t hn j) (Ych_dep n inpf cfa sc t j) _ (Fst_meas n inpf cfa sc t hn j)
    (Fst_dep n inpf cfa sc t hn j)]
  apply Measure.ext_of_singleton
  intro z
  set ρ := tapeLaw.map (Ych n inpf cfa sc t j)
  unfold glauberStep
  rw [Measure.bind_apply (measurableSet_singleton z) (measurable_of_countable _).aemeasurable,
    Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, lintegral_fintype, smul_eq_mul]
  simp only [Measure.bind_apply (measurableSet_singleton z) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  simp only [Measure.map_apply (Fst_meas n inpf cfa sc t hn j _) (measurableSet_singleton z),
    Measure.map_apply (measurable_of_countable (Function.update _ _)) (measurableSet_singleton z)]
  simp only [Fst_prob n inpf cfa sc t hn j hj]
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [condLaw_eq J h η ε δ q cfa sc hJ y i]
  ring

end Law3

section Law4
variable (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ)

lemma sweep_rows (ω : Tape) : ∀ j ≤ n, ∀ a < j, ∀ k,
    decide (chX n inpf cfa sc ω t (fun _ _ => 0) j a k < 0) =
      seqU (cyc n inpf cfa a) (fun _ : Fin (Mv n inpf) => Field.finite (hmv n inpf a))
        (uOf ω (sT n inpf t a) (Mv n inpf)) k := by
  intro j
  induction j with
  | zero => intro _ a ha; omega
  | succ j ih =>
    intro hj a ha k
    have hs : siteOf n inpf ω t j = j := by unfold siteOf; rw [if_pos (by omega)]
    by_cases haj : a = j
    · subst haj
      have hw : M11.wv n inpf (chX n inpf cfa sc ω t (fun _ _ => 0) a) a (suv n sc a) =
          fun _ => Field.finite (hmv n inpf a) := by
        funext k; unfold M11.wv suv; rw [if_pos (by omega), fld_zero]
      simp only [chX, hs, if_true]
      rw [decide_spv, decide_dU, hw]
    · simp only [chX, hs, haj, if_false]
      exact ih (by omega) a (by omega) k

lemma sweep_vec (ω : Tape) : Ych n inpf cfa sc t n ω =
    fun i : Fin n => sOut (cyc n inpf cfa i) (fun _ => Field.finite (hmv n inpf i)) (sT n inpf t i) ω := by
  funext i k
  unfold Ych sOut
  exact sweep_rows n inpf cfa sc t ω n le_rfl i i.isLt k

lemma sweep_law : tapeLaw.map (Ych n inpf cfa sc t n) =
    Measure.pi (fun i : Fin n => specLaw (cyc n inpf cfa i) (fun _ => Field.finite (hmv n inpf i))) := by
  have e : Ych n inpf cfa sc t n = fun ω (i : Fin n) =>
      sOut (cyc n inpf cfa i) (fun _ => Field.finite (hmv n inpf i)) (sT n inpf t i) ω := by
    funext ω; exact sweep_vec n inpf cfa sc t ω
  have hind : iIndepFun (fun (i : Fin n) ω =>
      sOut (cyc n inpf cfa i) (fun _ => Field.finite (hmv n inpf i)) (sT n inpf t i) ω) tapeLaw := by
    apply tape_iIndep (fun i : Fin n => Finset.Ico (uT n inpf t i) (uT n inpf t (i + 1)))
    · intro i i' hii'
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_Ico] at hx hx'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hl | hl
      · have := uT_mono n inpf t (show (i : ℕ) + 1 ≤ i' from hl); omega
      · have := uT_mono n inpf t (show (i' : ℕ) + 1 ≤ i from hl); omega
    · intro i; exact sOut_meas _ _ _
    · intro i ω ω' h
      apply sOut_dep
      intro k hk
      apply h
      rw [Finset.mem_Ico]
      exact ⟨le_trans (uT_lt_sT n inpf t i).le (Nat.le_add_right _ _), sT_read_lt n inpf t i k hk⟩
  rw [e, (iIndepFun_iff_map_fun_eq_pi_map (fun i => (sOut_meas _ _ _).aemeasurable)).1 hind]
  congr 1
  funext i
  exact S_law _ _ (Mv_ge3 n inpf) (cyc_valid n inpf cfa i (fun _ => hmv n inpf i)) _

end Law4

lemma Ych_law {n : ℕ} (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h η : Fin n → ℝ)
    (ε δ : ℝ) (q : Query n) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) :
    ∀ m, tapeLaw.map (Ych n (inp J h η ε δ q) cfa sc t (n + m)) =
      glauberRun (fun i : Fin n => specLaw (cyc n (inp J h η ε δ q) cfa i.val)
          (fun _ => Field.finite (hmv n (inp J h η ε δ q) i.val)))
        (fun s => sc * cycleInteraction J s)
        (Measure.pi (fun i : Fin n => specLaw (cyc n (inp J h η ε δ q) cfa i)
          (fun _ => Field.finite (hmv n (inp J h η ε δ q) i)))) m := by
  intro m
  induction m with
  | zero => rw [add_zero, sweep_law]; rfl
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by ring, law_step J h η ε δ q cfa sc t hn hJ (n + m) (by omega), ih]
    rfl

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

def chSpins (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (ω : Tape) : Fin n → Spins (Mv n inpf) :=
  fun i k => decide (chFin n inpf cfa sc ω t i.val k.val < 0)

theorem chFin_window (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (ω ω' : Tape)
    (hω : ∀ s, t ≤ s → s < t + Tch n inpf → ω s = ω' s) :
    ∀ a k, k < Mv n inpf → chFin n inpf cfa sc ω t a k = chFin n inpf cfa sc ω' t a k :=
  chX_window n inpf cfa sc t _ ω ω' (n + TTv n inpf)
    (fun s h1 h2 => hω s h1 (lt_of_lt_of_le h2 (uT_fin_le n inpf t)))

theorem chSpins_window (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (ω ω' : Tape)
    (hω : ∀ s, t ≤ s → s < t + Tch n inpf → ω s = ω' s) :
    chSpins n inpf cfa sc t ω = chSpins n inpf cfa sc t ω' := by
  funext i k
  unfold chSpins
  rw [chFin_window n inpf cfa sc t ω ω' hω i k k.isLt]

theorem chFin_spin (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (ω : Tape) (i k : ℕ)
    (hi : i < n) (hk : k < Mv n inpf) :
    chFin n inpf cfa sc ω t i k = spin (decide (chFin n inpf cfa sc ω t i k < 0)) :=
  pm_spin _ (chX_pm n inpf cfa sc ω t _ (n + TTv n inpf) i hi (by omega) k)

theorem chain_law (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h η : Fin n → ℝ)
    (ε δ : ℝ) (q : Query n) (cfa : ℕ → ℝ) (hcf : ∀ i < n, cfa i = 0 ∨ cfa i = 1) (sc : ℝ) (t : ℕ) :
    let inpf := inp J h η ε δ q
    let K : Fin n → CycleParameters (Mv n inpf) := fun i => cyc n inpf cfa i.val
    let w : Fin n → Fin (Mv n inpf) → Field := fun i _ => .finite (hmv n inpf i.val)
    Measurable (chSpins n inpf cfa sc t) ∧
      tapeLaw.map (chSpins n inpf cfa sc t) = systemRun K w J sc (systemBase K w) (TTv n inpf) := by
  intro inpf K w
  exact ⟨Ych_meas n inpf cfa sc t hn (n + TTv n inpf),
    Ych_law hn J hJ h η ε δ q cfa sc t (TTv n inpf)⟩

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Defs
variable (n : ℕ) (inpf : ℕ → ℝ)

def Kc (cfa : ℕ → ℝ) : Fin n → CycleParameters (Mv n inpf) := fun i => cyc n inpf cfa i.val

def wc : Fin n → Fin (Mv n inpf) → Field := fun i _ => .finite (hmv n inpf i.val)

def baseL (cfa : ℕ → ℝ) : Measure (Fin n → Spins (Mv n inpf)) := systemBase (Kc n inpf cfa) (wc n inpf)

def msgS (s : Fin n → Spins (Mv n inpf)) : ℝ :=
  ∏ i : Fin n, ((spin (s i ⟨0, by unfold Mv; omega⟩) - 1) * zv n inpf i.val + 1)

variable {n} (J : Matrix (Fin n) (Fin n) ℝ)

def Zc (cfa : ℕ → ℝ) (c : ℝ) : ℝ := ∫ s, Real.exp (c * cycleInteraction J s) ∂ baseL n inpf cfa

def Xc (cfa : ℕ → ℝ) : ℝ := ∫ s, Real.exp (cycleInteraction J s) * msgS n inpf s ∂ baseL n inpf cfa

end Defs

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

namespace MXT

lemma rmax_nonneg_x (f : ℕ → ℝ) : ∀ N, 0 ≤ rmax f N
  | 0 => le_rfl
  | N + 1 => le_trans (rmax_nonneg_x f N) (le_max_left _ _)

lemma rmax_ge (f : ℕ → ℝ) : ∀ N, ∀ k < N, f k ≤ rmax f N
  | 0 => fun k hk => absurd hk (Nat.not_lt_zero _)
  | N + 1 => fun k hk => by
    show f k ≤ max (rmax f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (rmax_ge f N k h) (le_max_left _ _)
    · subst h; exact le_max_right _ _

lemma pcw_nonneg_x {M : ℕ} (η : ℝ) (hη : 0 ≤ η) (p : Bool) (c : ℝ) (σ : Spins M) :
    0 ≤ pathCycleWeight η p (fun _ => Field.finite c) σ := by
  unfold pathCycleWeight zeroCycleBase cycleWeight
  split_ifs <;> positivity

lemma pcw_sum_pos_x {M : ℕ} (hM : 0 < M) (η : ℝ) (hη : 0 ≤ η) (p : Bool) (c : ℝ) :
    0 < ∑ σ : Spins M, pathCycleWeight η p (fun _ => Field.finite c) σ := by
  have hc : ∀ σ : Spins M, compatible (fun _ : Fin M => Field.finite c) σ := fun σ k => trivial
  have key : ∃ σ : Spins M, 0 < pathCycleWeight η p (fun _ => Field.finite c) σ := by
    by_cases h0 : η = 0
    · subst h0
      cases p
      · refine ⟨fun _ => false, ?_⟩
        unfold pathCycleWeight zeroCycleBase
        have hne : (fun _ : Fin M => false) ≠ fun _ => true := fun e => by
          have := congrFun e ⟨0, hM⟩; simp at this
        rw [if_pos rfl, if_pos (hc _), if_neg (by decide), Fintype.sum_bool, if_neg hne, if_pos rfl]
        positivity
      · refine ⟨oneJump false ⟨0, hM⟩, ?_⟩
        unfold pathCycleWeight zeroCycleBase
        rw [if_pos rfl, if_pos (hc _)]
        simp only [if_true]
        apply mul_pos _ (Real.exp_pos _)
        apply div_pos _ (by positivity)
        apply lt_of_lt_of_le (zero_lt_one)
        calc (1:ℝ) = if oneJump false ⟨0, hM⟩ = oneJump false (⟨0, hM⟩ : Fin M) then 1 else 0 := by simp
          _ ≤ ∑ r : Fin M, if oneJump false ⟨0, hM⟩ = oneJump false r then (1:ℝ) else 0 :=
              Finset.single_le_sum (f := fun r : Fin M => if oneJump false ⟨0, hM⟩ = oneJump false r then (1:ℝ) else 0)
                (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
          _ ≤ ∑ u : Bool, ∑ r : Fin M, if oneJump false ⟨0, hM⟩ = oneJump u r then (1:ℝ) else 0 := by
              rw [Fintype.sum_bool]
              have : 0 ≤ ∑ r : Fin M, (if oneJump false ⟨0, hM⟩ = oneJump true r then (1:ℝ) else 0) :=
                Finset.sum_nonneg (fun r _ => by split_ifs <;> norm_num)
              linarith
    · refine ⟨fun _ => false, ?_⟩
      unfold pathCycleWeight cycleWeight
      rw [if_neg h0, if_pos (hc _)]; positivity
  obtain ⟨σ, hσ⟩ := key
  exact lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => pcw_nonneg_x η hη p c τ) (Finset.mem_univ σ))

lemma tanh_ge (x : ℝ) (hx : 0 < x) : x / (1 + x) ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have ha := Real.exp_pos x
  have hb := Real.exp_pos (-x)
  have hab : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h1 : 1 + 2 * x ≤ Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; linarith [Real.add_one_le_exp (x + x)]
  have h2 := mul_le_mul_of_nonneg_right h1 hb.le
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

lemma alphaMesh_le (M : ℕ) (hM : 0 < M) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ alphaMesh M t ∧ 0 ≤ alpha t ∧ alphaMesh M t ≤ alpha t * (1 + t / M) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rcases ht.lt_or_eq with ht | ht
  · have hx : 0 < t / M := div_pos ht hM'
    have hth := tanh_ge (t / M) hx
    have htx : 0 < Real.tanh (t / M) := lt_of_lt_of_le (by positivity) hth
    have htt : 0 < Real.tanh t := lt_of_lt_of_le (div_pos ht (by linarith)) (tanh_ge t ht)
    unfold alphaMesh alpha
    rw [if_neg ht.ne', if_neg ht.ne']
    refine ⟨by positivity, by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht]
    have : t / M / (1 + t / M) * M ≤ Real.tanh (t / M) * M := mul_le_mul_of_nonneg_right hth hM'.le
    have e : t / M / (1 + t / M) * M = t / (1 + t / M) := by field_simp
    rw [e, div_le_iff₀ (by positivity)] at this
    nlinarith
  · subst ht; unfold alphaMesh alpha; simp

end MXT

open MXT in
theorem chain_tv' (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h η : Fin n → ℝ)
    (hspec : spectralWidth J * alpha (minField η) ≤ 1)
    (Hmix : ∀ (M : ℕ), 3 ≤ M →
      ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
      (∀ i, ValidCycle (K i) (w i)) →
      ∀ η0 : ℝ, 0 ≤ η0 → (∀ i, BoundedCycle η0 (K i)) →
      ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
        lam * spectralWidth J * alphaMesh M η0 < 1 →
        ∀ ε' : ℝ, 0 < ε' → ε' < 1 →
          ∀ t : ℕ, (t : ℝ) ≥ 2 * (1 / (1 - lam * spectralWidth J * alphaMesh M η0)) * n *
              Real.log ((annealingLength J : ℝ) / ε') →
            tv (systemRun K w J lam (systemBase K w) t) (systemTilt K w J lam) ≤ ε')
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (q : Query n)
    (cfa : ℕ → ℝ) (hcf : ∀ i < n, cfa i = 0 ∨ cfa i = 1) (sc : ℝ) (hsc : 0 ≤ sc)
    (hsc1 : sc ≤ lamv n (inp J h η ε δ q)) :
    let inpf := inp J h η ε δ q
    tv (systemRun (Kc n inpf cfa) (wc n inpf) J sc (baseL n inpf cfa) (TTv n inpf))
      (systemTilt (Kc n inpf cfa) (wc n inpf) J sc) ≤ epsp n inpf := by
  intro inpf
  have hinpf : inp J h η ε δ q = inpf := rfl
  have heps : inpf 1 = ε := inp_eps J h η ε δ q
  
  have hL1 : (1:ℝ) ≤ Lr n inpf := by unfold Lr LLv; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊(n:ℝ) * rnv n inpf⌋₊]
  have hL0 : (0:ℝ) < Lr n inpf := by linarith
  have hM3 : 3 ≤ Mv n inpf := by unfold Mv; omega
  have hMpos : 0 < Mv n inpf := by omega
  have hrnv : 0 ≤ rnv n inpf := rmax_nonneg_x _ _
  
  set η0 := minField η with hη0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hη0nn : 0 ≤ η0 := le_ciInf (fun i => abs_nonneg _)
  have hη0le : ∀ i : Fin n, η0 ≤ |η i| := fun i => ciInf_le (Finite.bddBelow_range _) i
  have hef : ∀ i : Fin n, ef n inpf i.val = η i := fun i => by
    unfold ef; exact inp_eta J h η ε δ q i.val i.isLt
  have hmfe : η0 ≤ mfev n inpf := by
    refine le_trans (hη0le ⟨0, hn⟩) ?_
    rw [← hef ⟨0, hn⟩]
    exact rmax_ge (fun k => |ef n inpf k|) n 0 hn
  
  have hBm : (Lr n inpf + Lr n inpf) * mfev n inpf ≤ Bm n inpf := by
    have ht : 0 ≤ tcmv n inpf := rmax_nonneg_x _ _
    have hs : 0 ≤ setav n inpf := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hnc : 0 ≤ ncv n inpf := by
      unfold ncv
      have := rmax_nonneg_x (fun k => |hf n inpf k|) n
      have := rmax_nonneg_x (fun k => |ef n inpf k|) n
      unfold mfhv mfev; positivity
    have he : 0 < inpf 1 := by rw [heps]; exact hε
    unfold Bm
    have a1 : 0 ≤ (tcmv n inpf + tcmv n inpf) * ((tcmv n inpf + tcmv n inpf + 1) * n + (setav n inpf + setav n inpf)) * 4 / inpf 1 := by positivity
    have a2 : 0 ≤ ncv n inpf * 30 / inpf 1 := by positivity
    have a3 : 0 ≤ (ncv n inpf * ncv n inpf * ncv n inpf * 2 / inpf 1 + 1) * 15 := by positivity
    linarith
  have hMgt : Bm n inpf < (Mv n inpf : ℝ) := by
    unfold Mv; push_cast
    have := Nat.lt_floor_add_one (Bm n inpf); linarith
  have hM2L : 2 * Lr n inpf * η0 ≤ (Mv n inpf : ℝ) := by
    nlinarith
  have hMpos' : (0:ℝ) < Mv n inpf := by exact_mod_cast hMpos
  have hratio : η0 / (Mv n inpf : ℝ) ≤ 1 / (2 * Lr n inpf) := by
    rw [div_le_div_iff₀ hMpos' (by linarith)]; linarith
  
  obtain ⟨hA0, hα0, hA⟩ := alphaMesh_le (Mv n inpf) hMpos η0 hη0nn
  set D := spectralWidth J with hD
  set A := alphaMesh (Mv n inpf) η0 with hAdef
  have hlam : lamv n inpf = 1 - 1 / Lr n inpf := rfl
  have hkey : sc * D * A ≤ 1 - 1 / (2 * Lr n inpf) := by
    have hinvL : 0 < 1 / Lr n inpf := by positivity
    have hsc1' : sc ≤ 1 - 1 / Lr n inpf := hsc1
    rcases le_or_gt 0 D with hD0 | hD0
    · have h1 : D * A ≤ 1 * (1 + 1 / (2 * Lr n inpf)) := by
        calc D * A ≤ D * (alpha η0 * (1 + η0 / Mv n inpf)) := mul_le_mul_of_nonneg_left hA hD0
          _ = (D * alpha η0) * (1 + η0 / Mv n inpf) := by ring
          _ ≤ 1 * (1 + 1 / (2 * Lr n inpf)) := by
            apply mul_le_mul hspec (by linarith) (by positivity) (by norm_num)
      have hDA : 0 ≤ D * A := mul_nonneg hD0 hA0
      have h2 : sc * (D * A) ≤ (1 - 1 / Lr n inpf) * (1 + 1 / (2 * Lr n inpf)) := by
        apply mul_le_mul hsc1' (by linarith) hDA (by linarith)
      have h3 : (1 - 1 / Lr n inpf) * (1 + 1 / (2 * Lr n inpf)) ≤ 1 - 1 / (2 * Lr n inpf) := by
        have : (1 - 1 / Lr n inpf) * (1 + 1 / (2 * Lr n inpf)) = 1 - 1 / (2 * Lr n inpf) - 1 / (2 * Lr n inpf ^ 2) := by
          field_simp; ring
        rw [this]; have : 0 < 1 / (2 * Lr n inpf ^ 2) := by positivity
        linarith
      calc sc * D * A = sc * (D * A) := by ring
        _ ≤ _ := h2.trans h3
    · have : sc * D * A ≤ 0 := by
        have : D * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD0.le hA0
        calc sc * D * A = sc * (D * A) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsc this
      have : 0 < 1 / (2 * Lr n inpf) := by positivity
      have : 1 / (2 * Lr n inpf) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  have hg : 1 / (2 * Lr n inpf) ≤ 1 - sc * D * A := by linarith
  have hgpos : 0 < 1 - sc * D * A := lt_of_lt_of_le (by positivity) hg
  have hC : 1 / (1 - sc * D * A) ≤ 2 * Lr n inpf := by
    rw [div_le_iff₀ hgpos]
    rw [div_le_iff₀ (by linarith)] at hg; linarith
  
  have hMS : 1 ≤ MSv n inpf := by
    have hx : 0 < msx n inpf := by
      unfold msx; rw [heps]; positivity
    unfold MSv ceilg
    by_cases h1 : (1:ℝ) ≤ msx n inpf
    · have : 1 ≤ ⌊msx n inpf⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    · have h0 : ⌊msx n inpf⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
      rw [h0]; simp only [Nat.cast_zero, zero_sub, Left.neg_neg_iff, hx, if_true, Nat.floor_one]; omega
  have hMS' : (1:ℝ) ≤ MSv n inpf := by exact_mod_cast hMS
  have hep0 : 0 < epsp n inpf := by unfold epsp; rw [heps]; positivity
  have hep1 : epsp n inpf < 1 := by
    unfold epsp; rw [heps, div_lt_one (by positivity)]
    have : (1:ℝ) ≤ Lr n inpf * (MSv n inpf : ℝ) := by nlinarith
    nlinarith
  
  have hrow : rowNorm J ≤ rnv n inpf := by
    unfold rowNorm
    apply ciSup_le; intro i
    have e : ∑ j, |J i j| = rsv n inpf i.val n := by
      unfold rsv; rw [Finset.sum_range]
      apply Finset.sum_congr rfl; intro j _
      unfold Jf; rw [show inpf = inp J h η ε δ q from rfl, inp_J J h η ε δ q i.val j.val i.isLt j.isLt]
    rw [e]; exact rmax_ge (fun k => rsv n inpf k n) n i.val i.isLt
  have hAL : ((annealingLength J : ℕ) : ℝ) ≤ (rnv n inpf + 1) * n + 1 := by
    unfold annealingLength; push_cast
    have h1 : (⌈rowNorm J⌉₊ : ℝ) ≤ ⌈rnv n inpf⌉₊ := by exact_mod_cast Nat.ceil_mono hrow
    have h2 := Nat.ceil_lt_add_one hrnv
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hAL1 : (1:ℝ) ≤ (annealingLength J : ℝ) := by
    unfold annealingLength; push_cast
    have : (0:ℝ) ≤ (n:ℝ) * (⌈rowNorm J⌉₊ : ℝ) := by positivity
    linarith
  have hlogA : 0 ≤ Real.log ((annealingLength J : ℝ) / epsp n inpf) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hep0]; linarith
  have hlogAB : Real.log ((annealingLength J : ℝ) / epsp n inpf) ≤
      Real.log (((rnv n inpf + 1) * n + 1) / epsp n inpf) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hAL hep0.le)
  have hT : (TTv n inpf : ℝ) ≥ 2 * (1 / (1 - sc * D * A)) * n *
      Real.log ((annealingLength J : ℝ) / epsp n inpf) := by
    unfold TTv; push_cast
    have hfl := Nat.lt_floor_add_one (Real.log (((rnv n inpf + 1) * n + 1) / epsp n inpf) * 4 * Lr n inpf * n)
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 2 * (1 / (1 - sc * D * A)) * n * Real.log ((annealingLength J : ℝ) / epsp n inpf) ≤
        2 * (2 * Lr n inpf) * n * Real.log ((annealingLength J : ℝ) / epsp n inpf) := by
      apply mul_le_mul_of_nonneg_right _ hlogA
      apply mul_le_mul_of_nonneg_right _ hn0
      linarith
    have h2 : 2 * (2 * Lr n inpf) * n * Real.log ((annealingLength J : ℝ) / epsp n inpf) ≤
        2 * (2 * Lr n inpf) * n * Real.log (((rnv n inpf + 1) * n + 1) / epsp n inpf) :=
      mul_le_mul_of_nonneg_left hlogAB (by positivity)
    have h3 : 2 * (2 * Lr n inpf) * n * Real.log (((rnv n inpf + 1) * n + 1) / epsp n inpf) =
        Real.log (((rnv n inpf + 1) * n + 1) / epsp n inpf) * 4 * Lr n inpf * n := by ring
    linarith
  
  have hval : ∀ i, ValidCycle (Kc n inpf cfa i) (wc n inpf i) := by
    intro i
    unfold ValidCycle Kc cyc specWeight wc
    exact ⟨abs_nonneg _, pcw_sum_pos_x hMpos _ (abs_nonneg _) _ _⟩
  have hbd : ∀ i, BoundedCycle η0 (Kc n inpf cfa i) := by
    intro i
    unfold BoundedCycle Kc cyc
    rw [hef i]; exact hη0le i
  have hlt : sc * D * A < 1 := by linarith [show 0 < 1 / (2 * Lr n inpf) by positivity]
  have hsc1'' : sc ≤ 1 := by
    have : sc ≤ 1 - 1 / Lr n inpf := hsc1
    linarith [show 0 < 1 / Lr n inpf by positivity]
  exact Hmix (Mv n inpf) hM3 (Kc n inpf cfa) (wc n inpf) hval η0 hη0nn hbd sc hsc hsc1'' hlt
    (epsp n inpf) hep0 hep1 (TTv n inpf) hT

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Meas
variable (n : ℕ) (inpf : ℕ → ℝ)

lemma siteOf_meas_j (t j : ℕ) : Measurable (fun ω : Tape => siteOf n inpf ω t j) := by
  unfold siteOf
  by_cases hj : j < n
  · simp only [hj, if_true]; exact measurable_const
  · simp only [hj, if_false]
    exact (((measurable_snd.comp (measurable_pi_apply _)).mul_const _).min measurable_const).nat_floor

lemma siteOf_lt_j (ω : Tape) (t j : ℕ) : siteOf n inpf ω t j < n + 1 := by
  unfold siteOf
  split_ifs with hj
  · omega
  · set x := min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1)
    by_cases hx : 0 ≤ x
    · rw [Nat.floor_lt hx]
      have : x ≤ (n : ℝ) - 1 := min_le_right _ _
      push_cast; linarith
    · rw [Nat.floor_of_nonpos (by linarith)]; omega

lemma spv_dU {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (k : ℕ) :
    spv (dU K w u k) = if seqU K w u k then -1 else 1 := by
  unfold spv dU
  rw [seqU_eq K w u k]
  by_cases h : u k - cP K w k (seqU K w u) < 0 <;> simp [h]

def enc3 (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2
def dec3 : Fin 3 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => 1

lemma dec_enc (x : ℝ) (hx : x = -1 ∨ x = 0 ∨ x = 1) : dec3 (enc3 x) = x := by
  rcases hx with rfl | rfl | rfl <;> norm_num [enc3, dec3]

lemma enc3_meas : Measurable enc3 := by
  unfold enc3
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

lemma chX_vals (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (ω : Tape) :
    ∀ j a k, chX n inpf cfa sc ω t (fun _ _ => 0) j a k = -1 ∨
      chX n inpf cfa sc ω t (fun _ _ => 0) j a k = 0 ∨ chX n inpf cfa sc ω t (fun _ _ => 0) j a k = 1 := by
  intro j
  induction j with
  | zero => intro a k; right; left; rfl
  | succ j ih =>
    intro a k
    have e : chX n inpf cfa sc ω t (fun _ _ => 0) (j + 1) a k = if a = siteOf n inpf ω t j then
        spv (dU (cyc n inpf cfa (siteOf n inpf ω t j))
          (wv n inpf (chX n inpf cfa sc ω t (fun _ _ => 0) j) (siteOf n inpf ω t j) (suv n sc j))
          (uOf ω (sT n inpf t j) (Mv n inpf)) k)
        else chX n inpf cfa sc ω t (fun _ _ => 0) j a k := rfl
    rw [e]
    split_ifs
    · unfold spv; split_ifs <;> simp
    · exact ih a k

def codeX (X : ℕ → ℕ → ℝ) : Fin (n + 1) → Fin (Mv n inpf) → Fin 3 := fun a k => enc3 (X a k)
def Xz (z : Fin (n + 1) → Fin (Mv n inpf) → Fin 3) : ℕ → ℕ → ℝ := fun a k =>
  if h : a < n + 1 ∧ k < Mv n inpf then dec3 (z ⟨a, h.1⟩ ⟨k, h.2⟩) else 0

lemma wv_code (X : ℕ → ℕ → ℝ) (hX : ∀ a k, X a k = -1 ∨ X a k = 0 ∨ X a k = 1) (s : ℕ) (hs : s < n + 1)
    (su : ℝ) : wv n inpf X s su = wv n inpf (Xz n inpf (codeX n inpf X)) s su := by
  have key : ∀ a < n + 1, ∀ k < Mv n inpf, Xz n inpf (codeX n inpf X) a k = X a k := by
    intro a ha k hk
    simp only [Xz, ha, hk, and_self, dite_true, codeX]
    exact dec_enc _ (hX a k)
  funext k
  simp only [wv, fld]
  have hsum : ∀ j ∈ Finset.range n, Jf n inpf s j * Xz n inpf (codeX n inpf X) j k =
      Jf n inpf s j * X j k := fun j hj => by rw [key j (by simp at hj; omega) k k.isLt]
  rw [Finset.sum_congr rfl hsum, key s hs k k.isLt]

lemma chX_meas (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) :
    ∀ j a k, Measurable (fun ω : Tape => chX n inpf cfa sc ω t (fun _ _ => 0) j a k) := by
  intro j
  induction j with
  | zero => intro a k; exact measurable_const
  | succ j ih =>
    intro a k
    have hcode : Measurable (fun ω : Tape => codeX n inpf (chX n inpf cfa sc ω t (fun _ _ => 0) j)) :=
      measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun k => enc3_meas.comp (ih a k)))
    let G : Tape × (ℕ × (Fin (n + 1) → Fin (Mv n inpf) → Fin 3)) → ℝ := fun p =>
      spv (dU (cyc n inpf cfa p.2.1) (wv n inpf (Xz n inpf p.2.2) p.2.1 (suv n sc j))
        (uOf p.1 (sT n inpf t j) (Mv n inpf)) k)
    have hG : Measurable G := by
      apply measurable_from_prod_countable_left
      intro y
      simp only [G, spv_dU]
      exact Measurable.ite ((seqU_meas _ _ _ k) (measurableSet_singleton true)) measurable_const
        measurable_const
    have hF : Measurable (fun ω : Tape =>
        spv (dU (cyc n inpf cfa (siteOf n inpf ω t j))
          (wv n inpf (chX n inpf cfa sc ω t (fun _ _ => 0) j) (siteOf n inpf ω t j) (suv n sc j))
          (uOf ω (sT n inpf t j) (Mv n inpf)) k)) := by
      have he : (fun ω : Tape =>
          spv (dU (cyc n inpf cfa (siteOf n inpf ω t j))
            (wv n inpf (chX n inpf cfa sc ω t (fun _ _ => 0) j) (siteOf n inpf ω t j) (suv n sc j))
            (uOf ω (sT n inpf t j) (Mv n inpf)) k)) =
          G ∘ (fun ω => (ω, (siteOf n inpf ω t j, codeX n inpf (chX n inpf cfa sc ω t (fun _ _ => 0) j)))) := by
        funext ω
        simp only [G, Function.comp]
        rw [wv_code n inpf _ (chX_vals n inpf cfa sc t ω j) _ (siteOf_lt_j n inpf ω t j)]
      rw [he]
      exact hG.comp (measurable_id.prodMk ((siteOf_meas_j n inpf t j).prodMk hcode))
    have hset : MeasurableSet {ω : Tape | a = siteOf n inpf ω t j} := by
      have : {ω : Tape | a = siteOf n inpf ω t j} = (fun ω => siteOf n inpf ω t j) ⁻¹' {a} := by
        ext ω; simp [eq_comm]
      rw [this]; exact (siteOf_meas_j n inpf t j) (measurableSet_singleton a)
    exact Measurable.ite hset hF (ih a k)

lemma chSpins_meas (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) : Measurable (chSpins n inpf cfa sc t) := by
  refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun k => ?_))
  have hm : Measurable (fun ω : Tape => chFin n inpf cfa sc ω t i.val k.val) := by
    unfold chFin; exact chX_meas n inpf cfa sc t _ _ _
  have : (fun ω : Tape => chSpins n inpf cfa sc t ω i k) =
      fun ω => if chFin n inpf cfa sc ω t i.val k.val < 0 then true else false := by
    funext ω
    simp only [chSpins]
    by_cases h : chFin n inpf cfa sc ω t i.val k.val < 0 <;> simp [h]
  rw [this]
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

end Meas

theorem chain_joint' (n : ℕ) (inpf : ℕ → ℝ) (τ : ℕ → ℕ) (hτ : ∀ c, τ c + Tch n inpf + 1 ≤ τ (c + 1))
    (cf : ℕ → ℕ → ℝ) (sc : ℕ → ℝ) (N : ℕ) :
    tapeLaw.map (fun ω (c : Fin N) => chSpins n inpf (cf c) (sc c) (τ c) ω) =
      Measure.pi (fun c : Fin N => tapeLaw.map (chSpins n inpf (cf c) (sc c) (τ c))) := by
  unfold tapeLaw
  exact JNT.joint_of_windows _ (T := Tch n inpf) τ (fun c => by have := hτ c; omega) (0, 0)
    (fun c => chSpins n inpf (cf c) (sc c) (τ c)) (fun c => chSpins_meas n inpf _ _ _)
    (fun c ω ω' h => chSpins_window n inpf (cf c) (sc c) (τ c) ω ω' h)

end TFIMPhaseDiagram.Classical.M11

end
end
section
set_option linter.all false

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical.QId
open TFIMPhaseDiagram.Classical

lemma open_path {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) : ∀ (m : ℕ) (a c : ι),
    (B ^ (m+1)) a c = ∑ σ : Fin (m+1) → ι, (if σ 0 = a then (1:ℝ) else 0) *
      ((∏ k : Fin m, B (σ k.castSucc) (σ k.succ)) * B (σ (Fin.last m)) c)
  | 0, a, c => by
    rw [pow_one, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Equiv.funUnique]
  | m+1, a, c => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [open_path B m, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← (Fin.consEquiv (fun _ : Fin (m+2) => ι)).sum_comp, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero]
    simp only [← Fin.succ_castSucc, Fin.cons_succ, ← Fin.succ_last, Fin.cons_one]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring

lemma cyc_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (Q : ι → ι) (m : ℕ) :
    ∑ σ : Fin (m+1) → ι, ∏ k : Fin (m+1), B (σ k) (if k = Fin.last m then Q (σ 0) else σ (next k)) =
      ∑ a, (B ^ (m+1)) a (Q a) := by
  simp_rw [open_path B m]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro σ _
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl; intro j _
    rw [if_neg (Fin.castSucc_lt_last j).ne, QIa.next_cs]
  · rw [if_pos rfl]

def Bc (c θ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => Real.exp (c * spin a) * (if a = b then Real.cosh θ else Real.sinh θ)

lemma Aw_sum (θ c : ℝ) (p : Bool) (m : ℕ) :
    ∑ σ : Fin (m+1) → Bool, QIa.Aw θ c p σ = ∑ a, ((Bc c θ) ^ (m+1)) a (xor a p) := by
  rw [← cyc_sum (Bc c θ) (fun a => xor a p) m]
  apply Finset.sum_congr rfl; intro σ _
  unfold QIa.Aw QIa.cycR
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro k _
  simp only [Bc, Matrix.of_apply, QIa.twist]
  exact mul_comm _ _

lemma submatrix_pow {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℝ) (e : β ≃ α) : ∀ k : ℕ, (B.submatrix e e) ^ k = (B ^ k).submatrix e e
  | 0 => by simp [Matrix.submatrix_one_equiv]
  | k+1 => by rw [pow_succ, submatrix_pow B e k, Matrix.submatrix_mul_equiv, pow_succ]

section Site
open TFIMPhaseDiagram.Classical.M11 TFIMPhaseDiagram.Classical.MI
variable (n : ℕ) (inpf : ℕ → ℝ)

lemma Tm_sub (i : ℕ) :
    M11.Tm n inpf i = (Bc (hmv n inpf i) (bev n inpf i)).submatrix finTwoEquiv finTwoEquiv := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [M11.Tm, Bc, finTwoEquiv, spin, chv, shv, Real.cosh_eq, Real.sinh_eq, sub_eq_add_neg]

lemma trv_eq (m : ℕ) (hM : Mv n inpf = m + 1) (i : ℕ) :
    trv n inpf i = ∑ σ : Fin (m+1) → Bool, QIa.Aw (bev n inpf i) (hmv n inpf i) false σ := by
  unfold trv Pm; rw [hM, Tm_sub, submatrix_pow, Aw_sum]
  simp [Fintype.sum_bool, Matrix.submatrix_apply, finTwoEquiv]
  ring

lemma offd_eq (m : ℕ) (hM : Mv n inpf = m + 1) (i : ℕ) :
    Pm n inpf i 0 1 + Pm n inpf i 1 0 = ∑ σ : Fin (m+1) → Bool, QIa.Aw (bev n inpf i) (hmv n inpf i) true σ := by
  unfold Pm; rw [hM, Tm_sub, submatrix_pow, Aw_sum]
  simp [Fintype.sum_bool, Matrix.submatrix_apply, finTwoEquiv]
  ring

lemma dfv_eq (m : ℕ) (hM : Mv n inpf = m + 1) (i : ℕ) (p : Bool) (hf : flv n inpf i = if p then 1 else 0) :
    dfv n inpf i = ∑ σ : Fin (m+1) → Bool, QIa.Aw (bev n inpf i) (hmv n inpf i) p σ := by
  unfold dfv
  have h1 := offd_eq n inpf m hM i
  have h2 := trv_eq n inpf m hM i
  unfold trv at h2
  rw [hf]
  cases p
  · simp only [Bool.false_eq_true, if_false, mul_zero, zero_add]; exact h2
  · simp only [if_true, mul_one]; rw [h1]; ring

lemma Aw_kap (m : ℕ) (hM : Mv n inpf = m + 1) (i : ℕ) (p : Bool) :
    ∑ σ : Fin (m+1) → Bool, QIa.Aw (bev n inpf i) (hmv n inpf i) p σ =
      QIa.kap m |ef n inpf i| p *
        ∑ σ : Fin (m+1) → Bool, pathCycleWeight |ef n inpf i| p (fun _ => Field.finite (hmv n inpf i)) σ := by
  have hb : bev n inpf i = |ef n inpf i| / ((m + 1 : ℕ) : ℝ) := by
    unfold bev; rw [hM, mul_one_div]
  rw [hb, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  exact QIa.Aw_eq _ (abs_nonneg _) p _ σ

end Site

end TFIMPhaseDiagram.Classical.QId

end
end
section
set_option linter.all false

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

def qiP {n : ℕ} : Query n → Fin n → Pauli
  | .partition => fun _ => .I
  | .xSubset S => fun i => if i ∈ S then .X else .I
  | .pauli P => P

section Dec
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma qi_tg : tg n (inp J h η ε δ q) = qtag q := inp_tag J h η ε δ q
lemma qi_cf (i : ℕ) (hi : i < n) : cf n (inp J h η ε δ q) i = qval q i := inp_q J h η ε δ q i hi
lemma qi_ef (i : ℕ) (hi : i < n) : ef n (inp J h η ε δ q) i = η ⟨i, hi⟩ := inp_eta J h η ε δ q i hi
lemma qi_hf (i : ℕ) (hi : i < n) : hf n (inp J h η ε δ q) i = h ⟨i, hi⟩ := inp_h J h η ε δ q i hi

lemma qi_flv (i : ℕ) (hi : i < n) :
    flv n (inp J h η ε δ q) i = if hasFlip (qiP q ⟨i, hi⟩) then 1 else 0 := by
  unfold flv; rw [qi_cf J h η ε δ q i hi, qi_tg]
  cases q with
  | partition => simp [qtag, qval, qiP, ind2, hasFlip]
  | xSubset S =>
    by_cases hS : (⟨i, hi⟩ : Fin n) ∈ S <;> simp [qtag, qval, qiP, ind2, hi, hS, hasFlip] <;> norm_num
  | pauli P => cases hP : P ⟨i, hi⟩ <;> simp [qtag, qval, qiP, ind2, hi, hP, hasFlip, pauliCode] <;> norm_num

lemma qi_zv (i : ℕ) (hi : i < n) :
    zv n (inp J h η ε δ q) i = if qiP q ⟨i, hi⟩ = .Y ∨ qiP q ⟨i, hi⟩ = .Z then 1 else 0 := by
  unfold zv; rw [qi_cf J h η ε δ q i hi, qi_tg]
  cases q with
  | partition => simp [qtag, qval, qiP, ind2]
  | xSubset S =>
    by_cases hS : (⟨i, hi⟩ : Fin n) ∈ S <;> simp [qtag, qval, qiP, ind2, hi, hS]
  | pauli P => cases hP : P ⟨i, hi⟩ <;> simp [qtag, qval, qiP, ind2, hi, hP, pauliCode] <;> norm_num

lemma qi_yv (i : ℕ) (hi : i < n) :
    yv n (inp J h η ε δ q) i = if qiP q ⟨i, hi⟩ = .Y then 1 else 0 := by
  unfold yv; rw [qi_cf J h η ε δ q i hi, qi_tg]
  cases q with
  | partition => simp [qtag, qval, qiP, ind2]
  | xSubset S =>
    by_cases hS : (⟨i, hi⟩ : Fin n) ∈ S <;> simp [qtag, qval, qiP, ind2, hi, hS]
  | pauli P => cases hP : P ⟨i, hi⟩ <;> simp [qtag, qval, qiP, ind2, hi, hP, pauliCode] <;> norm_num

lemma qi_negv (i : ℕ) (hi : i < n) :
    negv n (inp J h η ε δ q) i = if η ⟨i, hi⟩ < 0 then 1 else 0 := by
  unfold negv; rw [qi_ef J h η ε δ q i hi]

lemma qi_sigv : ∀ k ≤ n, sigv n (inp J h η ε δ q) k =
    ∏ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)),
      (if η i < 0 ∧ hasFlip (qiP q i) then (-1 : ℝ) else 1)
  | 0, _ => by simp [sigv]
  | k + 1, hk => by
    rw [sigv, qi_sigv k (by omega)]
    have hfilt : (Finset.univ.filter (fun i : Fin n => i.val < k + 1)) =
        insert (⟨k, by omega⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_insert (by simp)]
    rw [qi_flv J h η ε δ q k (by omega), qi_negv J h η ε δ q k (by omega)]
    by_cases h1 : η ⟨k, by omega⟩ < 0 <;> by_cases h2 : hasFlip (qiP q ⟨k, by omega⟩) <;>
      simp [h1, h2] <;> norm_num

lemma qi_reim : ∀ k ≤ n, (⟨(reim n (inp J h η ε δ q) k).1, (reim n (inp J h η ε δ q) k).2⟩ : ℂ) =
    ∏ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)), (if qiP q i = .Y then Complex.I else 1)
  | 0, _ => by simp [reim]; rfl
  | k + 1, hk => by
    have ih := qi_reim k (by omega)
    have hfilt : (Finset.univ.filter (fun i : Fin n => i.val < k + 1)) =
        insert (⟨k, by omega⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_insert (by simp), ← ih]
    simp only [reim]
    rw [qi_yv J h η ε δ q k (by omega)]
    by_cases hy : qiP q ⟨k, by omega⟩ = .Y
    · simp only [hy, if_true]; apply Complex.ext <;> simp
    · simp only [hy, if_false]; apply Complex.ext <;> simp

end Dec

end TFIMPhaseDiagram.Classical.M11

end
end
section
set_option linter.all false

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Meas
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma qi_hmv (i : ℕ) (hi : i < n) :
    hmv n (inp J h η ε δ q) i = h ⟨i, hi⟩ / (Mv n (inp J h η ε δ q) : ℝ) := by
  unfold hmv; rw [qi_hf J h η ε δ q i hi, mul_one_div]

lemma qi_baseL (cfa : ℕ → ℝ) (P : Fin n → Pauli) (hc : ∀ i : Fin n, decide (cfa i.val = 1) = hasFlip (P i)) :
    baseL n (inp J h η ε δ q) cfa = nuTilde (M := Mv n (inp J h η ε δ q)) h (fun i => |η i|) P := by
  unfold baseL systemBase nuTilde
  congr 1; funext i
  unfold Kc wc cyc
  rw [qi_ef J h η ε δ q i.val i.isLt, hc i]
  have : (fun _ : Fin (Mv n (inp J h η ε δ q)) => Field.finite (hmv n (inp J h η ε δ q) i.val)) =
      (fun _ => Field.finite (h i / (Mv n (inp J h η ε δ q) : ℝ))) := by
    funext k; rw [qi_hmv J h η ε δ q i.val i.isLt]
  simp only [Fin.eta]
  rw [this]
  rfl

lemma qi_msgS (s : Fin n → Spins (Mv n (inp J h η ε δ q))) :
    msgS n (inp J h η ε δ q) s = meshSign (qiP q) s := by
  unfold msgS meshSign
  apply Finset.prod_congr rfl; intro i _
  rw [qi_zv J h η ε δ q i.val i.isLt]
  simp only [Fin.eta]
  have hsum : (∑ k : Fin (Mv n (inp J h η ε δ q)), if k.val = 0 then spin (s i k) else 0) =
      spin (s i ⟨0, by unfold Mv; omega⟩) := by
    rw [Finset.sum_eq_single ⟨0, by unfold Mv; omega⟩]
    · simp
    · intro k _ hk; rw [if_neg]; intro h0; exact hk (Fin.ext h0)
    · simp
  split_ifs <;> simp [hsum]

lemma Mv_eq : Mv n (inp J h η ε δ q) = (Mv n (inp J h η ε δ q) - 1) + 1 := by unfold Mv; omega

lemma qi_D (P : Fin n → Pauli)
    (hf : ∀ i : Fin n, flv n (inp J h η ε δ q) i.val = if hasFlip (P i) then 1 else 0) :
    Matrix.trace (xSubset (flipSet P) * trotter 0 h (fun i => |η i|) (Mv n (inp J h η ε δ q))) =
      ((DFv n (inp J h η ε δ q) : ℝ) : ℂ) := by
  set m := Mv n (inp J h η ε δ q) - 1
  have hM : Mv n (inp J h η ε δ q) = m + 1 := Mv_eq J h η ε δ q
  rw [hM, QIa.D_formula h _ (fun i => abs_nonneg _) P]
  congr 1
  unfold DFv
  rw [← Fin.prod_univ_eq_prod_range (fun k => dfv n (inp J h η ε δ q) k) n]
  apply Finset.prod_congr rfl; intro i _
  rw [QId.dfv_eq n _ m hM i.val (hasFlip (P i)) (hf i), QId.Aw_kap n _ m hM i.val,
    qi_ef J h η ε δ q i.val i.isLt]
  simp only [Fin.eta]
  congr 1
  apply Finset.sum_congr rfl; intro σ _
  rw [qi_hmv J h η ε δ q i.val i.isLt, hM]

lemma qi_D0 :
    Matrix.trace (trotter 0 h (fun i => |η i|) (Mv n (inp J h η ε δ q))) =
      ((D0v n (inp J h η ε δ q) : ℝ) : ℂ) := by
  set m := Mv n (inp J h η ε δ q) - 1
  have hM : Mv n (inp J h η ε δ q) = m + 1 := Mv_eq J h η ε δ q
  have hfs : flipSet (fun _ : Fin n => Pauli.I) = ∅ := by
    unfold flipSet; ext i; simp [hasFlip]
  have := QIa.D_formula (m := m) h (fun i => |η i|) (fun i => abs_nonneg _) (fun _ => Pauli.I)
  rw [hfs, QIc.xSubset_empty', Matrix.one_mul] at this
  rw [hM, this]
  congr 1
  unfold D0v
  rw [← Fin.prod_univ_eq_prod_range (fun k => trv n (inp J h η ε δ q) k) n]
  apply Finset.prod_congr rfl; intro i _
  rw [QId.trv_eq n _ m hM i.val, QId.Aw_kap n _ m hM i.val, qi_ef J h η ε δ q i.val i.isLt]
  simp only [Fin.eta, hasFlip]
  congr 1
  apply Finset.sum_congr rfl; intro σ _
  rw [qi_hmv J h η ε δ q i.val i.isLt, hM]
  show pathCycleWeight _ _ _ σ = _
  simp [hasFlip]

lemma qi_D0_pos : 0 < D0v n (inp J h η ε δ q) := by
  set m := Mv n (inp J h η ε δ q) - 1
  have hM : Mv n (inp J h η ε δ q) = m + 1 := Mv_eq J h η ε δ q
  unfold D0v
  apply Finset.prod_pos; intro i hi
  rw [Finset.mem_range] at hi
  rw [QId.trv_eq n _ m hM i, QId.Aw_kap n _ m hM i]
  apply mul_pos
  · unfold QIa.kap
    by_cases h0 : |ef n (inp J h η ε δ q) i| = 0
    · rw [if_pos h0]; norm_num
    · rw [if_neg h0]
      have hp : 0 < |ef n (inp J h η ε δ q) i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hp' : 0 < |ef n (inp J h η ε δ q) i| / ((m + 1 : ℕ) : ℝ) := div_pos hp (by positivity)
      apply pow_pos; apply Real.sqrt_pos.mpr
      exact mul_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr hp')
  · exact QIa.pcw_sum_pos _ (abs_nonneg _) _ _

lemma nuTilde_int_pos {M : ℕ} (P : Fin n → Pauli) (hM : 0 < M) (f : (Fin n → Spins M) → ℝ) (hf : ∀ s, 0 < f s) :
    0 < ∫ s, f s ∂ nuTilde (M := M) h (fun i => |η i|) P := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  unfold nuTilde pathCycleLaw
  have hq : ∀ (i : Fin n) (σ : Spins (m+1)), 0 ≤ pathCycleProb (|η i|) (hasFlip (P i)) (fun _ => Field.finite (h i / ((m+1 : ℕ) : ℝ))) σ :=
    fun i σ => by
      unfold pathCycleProb normalize
      apply div_nonneg
      · exact QIa.pcw_nonneg _ (abs_nonneg _) _ _ σ
      · exact Finset.sum_nonneg (fun τ _ => QIa.pcw_nonneg _ (abs_nonneg _) _ _ τ)
  rw [QIa.integral_pi_finite _ hq]
  have hsum1 : ∀ i, ∑ σ : Spins (m+1), pathCycleProb (|η i|) (hasFlip (P i)) (fun _ => Field.finite (h i / ((m+1 : ℕ) : ℝ))) σ = 1 := by
    intro i; unfold pathCycleProb normalize
    rw [← Finset.sum_div, div_self (QIa.pcw_sum_pos _ (abs_nonneg _) _ _).ne']
  have htot : ∑ s : Fin n → Spins (m+1), ∏ i, pathCycleProb (|η i|) (hasFlip (P i))
      (fun _ => Field.finite (h i / ((m+1 : ℕ) : ℝ))) (s i) = 1 := by
    rw [← Fintype.prod_sum (fun i σ => pathCycleProb (|η i|) (hasFlip (P i))
      (fun _ => Field.finite (h i / ((m+1 : ℕ) : ℝ))) σ)]
    exact Finset.prod_eq_one (fun i _ => hsum1 i)
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (by rw [htot]; norm_num)
  apply Finset.sum_pos' (fun s _ => mul_nonneg (Finset.prod_nonneg (fun i _ => hq i _)) (hf s).le)
  refine ⟨s, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (Finset.prod_nonneg (fun i _ => hq i _)) (Ne.symm hs)) (hf s)⟩

end Meas

end TFIMPhaseDiagram.Classical.M11

end
end
section
set_option linter.all false

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

theorem target_formula' (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h η : Fin n → ℝ)
    (ε δ : ℝ) (q : Query n) :
    let inpf := inp J h η ε δ q
    let num : ℝ := sigv n inpf n * DFv n inpf * Xc inpf J (flv n inpf)
    let den : ℝ := D0v n inpf * Zc inpf J (fun _ => 0) 1
    0 < den ∧ |sigv n inpf n * DFv n inpf * Zc inpf J (flv n inpf) 1| ≤ den ∧
    (∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1) ∧
    trotterTarget J h η (Mv n inpf) q =
      (match q with
        | .partition => ((den : ℝ) : ℂ)
        | _ => (⟨(reim n inpf n).1, (reim n inpf n).2⟩ : ℂ) * ((num / den : ℝ) : ℂ)) := by
  intro inpf num den
  have hM : Mv n inpf = (Mv n inpf - 1) + 1 := Mv_eq J h η ε δ q
  have hMpos : 0 < Mv n inpf := by unfold Mv; omega
  have hηa : ∀ i, 0 ≤ (fun i => |η i|) i := fun i => abs_nonneg _
  
  have id3 : ∀ P : Fin n → Pauli, Matrix.trace (pauliString P * trotter J h (fun i => |η i|) (Mv n inpf)) =
      Complex.I ^ yCount P * Matrix.trace (xSubset (flipSet P) * trotter 0 h (fun i => |η i|) (Mv n inpf)) *
        ((∫ s, Real.exp (cycleInteraction J s) * meshSign P s ∂nuTilde (M := Mv n inpf) h (fun i => |η i|) P : ℝ) : ℂ) := by
    intro P; rw [hM]; exact QIa.identity3 J h _ hηa P
  
  have hflv : ∀ i : Fin n, flv n inpf i.val = if hasFlip (qiP q i) then 1 else 0 := by
    intro i; rw [qi_flv J h η ε δ q i.val i.isLt]
  have hdec : ∀ i : Fin n, decide (flv n inpf i.val = 1) = hasFlip (qiP q i) := by
    intro i; rw [hflv i]; cases hasFlip (qiP q i) <;> simp
  set PF : Fin n → Pauli := fun i => if hasFlip (qiP q i) then Pauli.X else Pauli.I with hPF
  have hPFf : ∀ i, hasFlip (PF i) = hasFlip (qiP q i) := by
    intro i; simp only [hPF]; split_ifs with h1
    · rw [h1]; rfl
    · rw [Bool.not_eq_true] at h1; rw [h1]; rfl
  have hdecF : ∀ i : Fin n, decide (flv n inpf i.val = 1) = hasFlip (PF i) := by
    intro i; rw [hdec i, hPFf]
  have hdec0 : ∀ i : Fin n, decide ((fun _ : ℕ => (0:ℝ)) i.val = 1) = hasFlip ((fun _ => Pauli.I) i) := by
    intro i; simp [hasFlip]
  have hbF : baseL n inpf (flv n inpf) = nuTilde (M := Mv n inpf) h (fun i => |η i|) (qiP q) :=
    qi_baseL J h η ε δ q _ _ hdec
  have hbF' : baseL n inpf (flv n inpf) = nuTilde (M := Mv n inpf) h (fun i => |η i|) PF :=
    qi_baseL J h η ε δ q _ _ hdecF
  have hb0 : baseL n inpf (fun _ => 0) = nuTilde (M := Mv n inpf) h (fun i => |η i|) (fun _ => Pauli.I) :=
    qi_baseL J h η ε δ q _ _ hdec0
  
  have hy0 : yCount (fun _ : Fin n => Pauli.I) = 0 := by unfold yCount; simp
  have hm0 : ∀ s : Fin n → Spins (Mv n inpf), meshSign (fun _ : Fin n => Pauli.I) s = 1 := by
    intro s; unfold meshSign; simp
  have hf0 : flipSet (fun _ : Fin n => Pauli.I) = ∅ := by unfold flipSet; ext i; simp [hasFlip]
  have hyF : yCount PF = 0 := by
    unfold yCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp only [hPF]; split_ifs <;> simp
  have hmF : ∀ s : Fin n → Spins (Mv n inpf), meshSign PF s = 1 := by
    intro s; unfold meshSign; apply Finset.prod_eq_one; intro i _
    simp only [hPF]; split_ifs with h1 h2 h3 <;> simp at *
  have hfF : flipSet PF = flipSet (qiP q) := by unfold flipSet; ext i; simp [hPFf]
  
  have hZ0 : Zc inpf J (fun _ => 0) 1 =
      ∫ s, Real.exp (cycleInteraction J s) * meshSign (fun _ : Fin n => Pauli.I) s
        ∂nuTilde (M := Mv n inpf) h (fun i => |η i|) (fun _ => Pauli.I) := by
    unfold Zc; rw [hb0]; simp [hm0]
  have hZF : Zc inpf J (flv n inpf) 1 =
      ∫ s, Real.exp (cycleInteraction J s) * meshSign PF s ∂nuTilde (M := Mv n inpf) h (fun i => |η i|) PF := by
    unfold Zc; rw [hbF']; simp [hmF]
  have hXc : Xc inpf J (flv n inpf) =
      ∫ s, Real.exp (cycleInteraction J s) * meshSign (qiP q) s ∂nuTilde (M := Mv n inpf) h (fun i => |η i|) (qiP q) := by
    unfold Xc; rw [hbF]; congr 1; funext s; rw [qi_msgS J h η ε δ q s]
  have hDF := qi_D J h η ε δ q (qiP q) hflv
  have hD0 := qi_D0 J h η ε δ q
  
  have hden : Matrix.trace (trotter J h η (Mv n inpf)) = ((den : ℝ) : ℂ) := by
    rw [QIb.tr_conj_trot1, ← Matrix.one_mul (trotter J h (fun i => |η i|) (Mv n inpf)), ← QIb.pauliI_one, id3,
      hy0, hf0, QIc.xSubset_empty', Matrix.one_mul, hD0, ← hZ0]
    simp only [den]; push_cast; ring
  
  have hsig : QIb.psign η (qiP q) = ((sigv n inpf n : ℝ) : ℂ) := by
    rw [qi_sigv J h η ε δ q n le_rfl]
    unfold QIb.psign
    have : (Finset.univ.filter (fun i : Fin n => i.val < n)) = Finset.univ := by
      ext i; simp [i.isLt]
    rw [this]; push_cast
    apply Finset.prod_congr rfl; intro i _
    cases hP : qiP q i <;> simp [hasFlip, hP] <;> split_ifs <;> simp
  have hreim : (⟨(reim n inpf n).1, (reim n inpf n).2⟩ : ℂ) = Complex.I ^ yCount (qiP q) := by
    rw [qi_reim J h η ε δ q n le_rfl]
    have : (Finset.univ.filter (fun i : Fin n => i.val < n)) = Finset.univ := by ext i; simp [i.isLt]
    rw [this, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
  have hnum : Matrix.trace (pauliString (qiP q) * trotter J h η (Mv n inpf)) =
      Complex.I ^ yCount (qiP q) * ((num : ℝ) : ℂ) := by
    rw [QIb.tr_conj_trot, id3, hDF, ← hXc, hsig]; simp only [num]; push_cast; ring
  have hFtr : Matrix.trace (xSubset (flipSet (qiP q)) * trotter J h (fun i => |η i|) (Mv n inpf)) =
      ((DFv n inpf * Zc inpf J (flv n inpf) 1 : ℝ) : ℂ) := by
    rw [QIa.xSubset_eq]
    change Matrix.trace (pauliString PF * _) = _
    rw [id3, hyF, hfF, hDF, ← hZF]; push_cast; ring
  have hden' : Matrix.trace (trotter J h (fun i => |η i|) (Mv n inpf)) = ((den : ℝ) : ℂ) := by
    rw [← QIb.tr_conj_trot1]; exact hden
  have hsig1 : |sigv n inpf n| = 1 := by
    rw [qi_sigv J h η ε δ q n le_rfl, Finset.abs_prod]
    apply Finset.prod_eq_one; intro i _; split_ifs <;> simp
  have hZpos : 0 < Zc inpf J (fun _ => 0) 1 := by
    rw [hZ0]; apply nuTilde_int_pos h η _ hMpos; intro s; rw [hm0, mul_one]; exact Real.exp_pos _
  have hdenpos : 0 < den := mul_pos (qi_D0_pos J h η ε δ q) hZpos
  have hbound : |sigv n inpf n * DFv n inpf * Zc inpf J (flv n inpf) 1| ≤ den := by
    have := QIc.tr_xF_le J h (fun i => |η i|) (Mv n inpf) (flipSet (qiP q))
    rw [hFtr, hden', Complex.ofReal_re, Complex.ofReal_re] at this
    rw [mul_assoc, abs_mul, hsig1, one_mul]; exact this
  have hfl : ∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1 := by
    intro i hi; rw [qi_flv J h η ε δ q i hi]; split_ifs <;> simp
  refine ⟨hdenpos, hbound, hfl, ?_⟩
  have hd0 : ((den : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdenpos.ne'
  rw [hreim]
  cases q with
  | partition => exact hden
  | xSubset S =>
    simp only [trotterTarget]
    rw [show xSubset S = pauliString (qiP (Query.xSubset S)) from rfl, hnum, hden]
    push_cast; field_simp
  | pauli P =>
    simp only [trotterTarget]
    rw [show P = qiP (Query.pauli P) from rfl, hnum, hden]
    push_cast; field_simp
    simp only [qiP]; ring

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

theorem target_formula (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h η : Fin n → ℝ)
    (ε δ : ℝ) (q : Query n) :
    let inpf := inp J h η ε δ q
    let num : ℝ := sigv n inpf n * DFv n inpf * Xc inpf J (flv n inpf)
    let den : ℝ := D0v n inpf * Zc inpf J (fun _ => 0) 1
    0 < den ∧ |sigv n inpf n * DFv n inpf * Zc inpf J (flv n inpf) 1| ≤ den ∧
    (∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1) ∧
    trotterTarget J h η (Mv n inpf) q =
      (match q with
        | .partition => ((den : ℝ) : ℂ)
        | _ => (⟨(reim n inpf n).1, (reim n inpf n).2⟩ : ℂ) * ((num / den : ℝ) : ℂ)) := by
  apply target_formula' <;> assumption

theorem chain_tv (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h η : Fin n → ℝ)
    (hspec : spectralWidth J * alpha (minField η) ≤ 1)
    (Hmix : ∀ (M : ℕ), 3 ≤ M →
      ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
      (∀ i, ValidCycle (K i) (w i)) →
      ∀ η0 : ℝ, 0 ≤ η0 → (∀ i, BoundedCycle η0 (K i)) →
      ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
        lam * spectralWidth J * alphaMesh M η0 < 1 →
        ∀ ε' : ℝ, 0 < ε' → ε' < 1 →
          ∀ t : ℕ, (t : ℝ) ≥ 2 * (1 / (1 - lam * spectralWidth J * alphaMesh M η0)) * n *
              Real.log ((annealingLength J : ℝ) / ε') →
            tv (systemRun K w J lam (systemBase K w) t) (systemTilt K w J lam) ≤ ε')
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (q : Query n)
    (cfa : ℕ → ℝ) (hcf : ∀ i < n, cfa i = 0 ∨ cfa i = 1) (sc : ℝ) (hsc : 0 ≤ sc)
    (hsc1 : sc ≤ lamv n (inp J h η ε δ q)) :
    let inpf := inp J h η ε δ q
    tv (systemRun (Kc n inpf cfa) (wc n inpf) J sc (baseL n inpf cfa) (TTv n inpf))
      (systemTilt (Kc n inpf cfa) (wc n inpf) J sc) ≤ epsp n inpf 
 := by
  apply chain_tv' <;> assumption

theorem chain_joint (n : ℕ) (inpf : ℕ → ℝ) (τ : ℕ → ℕ) (hτ : ∀ c, τ c + Tch n inpf + 1 ≤ τ (c + 1))
    (cf : ℕ → ℕ → ℝ) (sc : ℕ → ℝ) (N : ℕ) :
    tapeLaw.map (fun ω (c : Fin N) => chSpins n inpf (cf c) (sc c) (τ c) ω) =
      Measure.pi (fun c : Fin N => tapeLaw.map (chSpins n inpf (cf c) (sc c) (τ c))) := by
  apply chain_joint' <;> assumption

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open TFIMPhaseDiagram.Classical

section Gen
variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

lemma pi_marg {N : ℕ} {β : Type} [Fintype β] (μ : Fin N → Measure A) [∀ c, IsProbabilityMeasure (μ c)]
    (T : β → Fin N) (hT : Function.Injective T) :
    (Measure.pi μ).map (fun v b => v (T b)) = Measure.pi (fun b => μ (T b)) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  have hm : Measurable (fun (v : Fin N → A) b => v (T b)) := measurable_of_countable _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set t : Fin N → Set A := Function.extend T s (fun _ => Set.univ) with ht
  have hpre : (fun (v : Fin N → A) b => v (T b)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h c
      by_cases hc : ∃ b, T b = c
      · obtain ⟨b, rfl⟩ := hc
        rw [ht, hT.extend_apply]; exact h b
      · rw [ht, Function.extend_apply' _ _ _ hc]; trivial
    · intro h b
      have := h (T b)
      rwa [ht, hT.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image T))]
  · rw [Finset.prod_image (fun x _ y _ hxy => hT hxy)]
    apply Finset.prod_congr rfl
    intro b _
    rw [ht, hT.extend_apply]
  · intro c _ hc
    have hc' : ¬ ∃ b, T b = c := by
      rintro ⟨b, rfl⟩; exact hc (Finset.mem_image_of_mem T (Finset.mem_univ b))
    rw [ht, Function.extend_apply' _ _ _ hc', measure_univ]

lemma pi_singleton {ι : Type} [Fintype ι] (μ : ι → Measure A) [∀ c, IsProbabilityMeasure (μ c)] (x : ι → A) :
    Measure.pi μ {x} = ∏ i, μ i {x i} := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]

lemma pi_curry {r : ℕ} {β : Type} [Fintype β] (ν : Fin r × β → Measure A) [∀ p, IsProbabilityMeasure (ν p)] :
    (Measure.pi ν).map (fun v ρ b => v (ρ, b)) = Measure.pi (fun ρ => Measure.pi (fun b => ν (ρ, b))) := by
  classical
  have : Countable (Fin r × β → A) := inferInstance
  have : Finite β := inferInstance
  rw [Measure.ext_iff_singleton]
  intro ξ
  have hm : Measurable (fun (v : Fin r × β → A) ρ b => v (ρ, b)) := measurable_of_countable _
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have hpre : (fun (v : Fin r × β → A) ρ b => v (ρ, b)) ⁻¹' {ξ} = {fun p => ξ p.1 p.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; funext p; rw [← h]
    · intro h; subst h; rfl
  rw [hpre, pi_singleton, pi_singleton, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro ρ _
  rw [pi_singleton]

lemma int_tv {B : Type} [MeasurableSpace B] [Fintype B] [MeasurableSingletonClass B]
    (μ ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : B → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * C * tv μ ν := by
  classical
  rw [integral_fintype, integral_fintype]
  simp only [smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  set d : B → ℝ := fun x => μ.real {x} - ν.real {x} with hd
  have e1 : ∀ x, μ.real {x} * f x - ν.real {x} * f x = f x * d x := fun x => by rw [hd]; ring
  simp only [e1]
  set E : Finset B := Finset.univ.filter (fun x => 0 ≤ d x) with hE
  have hsE : ∑ x ∈ E, d x = μ.real (E : Set B) - ν.real (E : Set B) := by
    rw [Finset.sum_sub_distrib, sum_measureReal_singleton, sum_measureReal_singleton]
  have hsEc : ∑ x ∈ Eᶜ, d x = μ.real ((Eᶜ : Finset B) : Set B) - ν.real ((Eᶜ : Finset B) : Set B) := by
    rw [Finset.sum_sub_distrib, sum_measureReal_singleton, sum_measureReal_singleton]
  have h1 := P16.le_tv μ ν (E : Set B) (Finset.measurableSet _)
  have h2 := P16.le_tv μ ν ((Eᶜ : Finset B) : Set B) (Finset.measurableSet _)
  have habs : ∑ x, |d x| = ∑ x ∈ E, d x - ∑ x ∈ Eᶜ, d x := by
    rw [← Finset.sum_add_sum_compl E (fun x => |d x|)]
    have a1 : ∑ x ∈ E, |d x| = ∑ x ∈ E, d x := Finset.sum_congr rfl (fun x hx => by
      rw [hE, Finset.mem_filter] at hx; exact abs_of_nonneg hx.2)
    have a2 : ∑ x ∈ Eᶜ, |d x| = ∑ x ∈ Eᶜ, -d x := Finset.sum_congr rfl (fun x hx => by
      rw [Finset.mem_compl, hE, Finset.mem_filter] at hx; push Not at hx; exact abs_of_neg (hx (Finset.mem_univ _)))
    rw [a1, a2, Finset.sum_neg_distrib]; ring
  have hd2 : ∑ x, |d x| ≤ 2 * tv μ ν := by
    rw [habs, hsE, hsEc]
    have := abs_le.1 h1; have := abs_le.1 h2; linarith
  calc |∑ x, f x * d x| ≤ ∑ x, |f x * d x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, C * |d x| := Finset.sum_le_sum (fun x _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _))
    _ = C * ∑ x, |d x| := by rw [Finset.mul_sum]
    _ ≤ C * (2 * tv μ ν) := mul_le_mul_of_nonneg_left hd2 hC
    _ = 2 * C * tv μ ν := by ring
  all_goals exact Integrable.of_finite

end Gen

section Hoeff
variable {X : Type} [MeasurableSpace X]

lemma tail_one (Pv : Measure X) [IsProbabilityMeasure Pv] (g : X → ℝ) (hg : Measurable g) (B : ℝ) (hB0 : 0 < B)
    (hB : ∀ x, |g x| ≤ B) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => Pv)).real {ξ | (N : ℝ) * t ≤ ∑ a, (g (ξ a) - ∫ x, g x ∂Pv)} ≤
      Real.exp (-((N : ℝ) * t ^ 2) / (2 * B ^ 2)) := by
  set Q := Measure.pi (fun _ : Fin N => Pv)
  set Y : Fin N → (Fin N → X) → ℝ := fun a ξ => g (ξ a) - ∫ x, g x ∂Pv with hY
  have hindep : iIndepFun Y Q :=
    iIndepFun_pi (μ := fun _ : Fin N => Pv) (X := fun _ x => g x - ∫ x, g x ∂Pv)
      (fun _ => (hg.sub_const _).aemeasurable)
  have hsub : ∀ a ∈ (Finset.univ : Finset (Fin N)), HasSubgaussianMGF (Y a) ((‖B - (-B)‖₊ / 2) ^ 2) Q := by
    intro a _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := Q) (X := fun ξ => g (ξ a)) (a := -B) (b := B)
      (hg.comp (measurable_pi_apply a)).aemeasurable
      (Filter.Eventually.of_forall fun ξ => by
        simp only [Set.mem_Icc]; exact abs_le.1 (hB _))
    have hm : ∫ ξ, g (ξ a) ∂Q = ∫ x, g x ∂Pv :=
      integral_comp_eval (μ := fun _ : Fin N => Pv) (i := a) (f := g) hg.aestronglyMeasurable
    rw [hm] at h
    exact h
  have hNt : (0:ℝ) ≤ N * t := by positivity
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hNt
  have hsumc : ((∑ _a : Fin N, (‖B - (-B)‖₊ / 2) ^ 2 : NNReal) : ℝ) = N * B ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : ‖B - (-B)‖ = 2 * B := by
      rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
    rw [this]; ring
  rw [hsumc] at hH
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have e : -((N : ℝ) * t) ^ 2 / (2 * (N * B ^ 2)) = -((N : ℝ) * t ^ 2) / (2 * B ^ 2) := by
    field_simp
  rw [e] at hH
  exact hH

lemma mean_hoeff (Pv : Measure X) [IsProbabilityMeasure Pv] (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB0 : 0 < B)
    (hB : ∀ x, |f x| ≤ B) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => Pv)).real {ξ | t ≤ |(∑ a, f (ξ a)) / N - ∫ x, f x ∂Pv|} ≤
      2 * Real.exp (-((N : ℝ) * t ^ 2) / (2 * B ^ 2)) := by
  set Q := Measure.pi (fun _ : Fin N => Pv)
  have h1 := tail_one Pv f hf B hB0 hB N hN t ht
  have h2 := tail_one Pv (fun x => -f x) hf.neg B hB0 (fun x => by rw [abs_neg]; exact hB x) N hN t ht
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hsub : {ξ : Fin N → X | t ≤ |(∑ a, f (ξ a)) / N - ∫ x, f x ∂Pv|} ⊆
      {ξ | (N : ℝ) * t ≤ ∑ a, (f (ξ a) - ∫ x, f x ∂Pv)} ∪
        {ξ | (N : ℝ) * t ≤ ∑ a, (-f (ξ a) - ∫ x, -f x ∂Pv)} := by
    intro ξ hξ
    simp only [Set.mem_setOf_eq, Set.mem_union] at hξ ⊢
    rw [integral_neg]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    set S := ∑ a, f (ξ a)
    set m := ∫ x, f x ∂Pv
    have hS : S = N * (S / N) := by field_simp
    rcases le_abs'.1 hξ with h | h
    · right; rw [hS]; nlinarith
    · left; rw [hS]; nlinarith
  calc Q.real {ξ | t ≤ |(∑ a, f (ξ a)) / N - ∫ x, f x ∂Pv|}
      ≤ Q.real ({ξ | (N : ℝ) * t ≤ ∑ a, (f (ξ a) - ∫ x, f x ∂Pv)} ∪
          {ξ | (N : ℝ) * t ≤ ∑ a, (-f (ξ a) - ∫ x, -f x ∂Pv)}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end Hoeff

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open TFIMPhaseDiagram.Classical

section Est
variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

lemma real_map_preimage {B : Type} [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    (μ : Measure A) (f : A → B) (S : Set B) : (μ.map f).real S = μ.real (f ⁻¹' S) := by
  rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_of_countable f) S.to_countable.measurableSet]

lemma est_prob (ν : Measure A) [IsProbabilityMeasure ν] (L : ℕ) (hL : 1 ≤ L) (V : A → ℝ)
    (hV : ∀ x, |V x| ≤ (L : ℝ)) (ε' : ℝ) (hε' : 0 < ε' ∧ ε' < 1)
    (approx : Fin L → Measure A) [hap : ∀ i, IsProbabilityMeasure (approx i)]
    (htv : ∀ i : Fin L, tv (approx i) (P16.stageM ν L V i) ≤ 1 / (8 * (baseSamples L ε' : ℝ)))
    (c r : ℕ) (hr : r = 2 * c + 1) (δ' : ℝ) (hδ' : 0 < δ') (hc : 16 * Real.log (1 / δ') ≤ c)
    (N : ℕ) (μ : Fin N → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (T : Fin r × (Fin L × Fin (productSamples L ε')) → Fin N) (hT : Function.Injective T)
    (hμ : ∀ ρ i j, μ (T (ρ, (i, j))) = approx i) :
    1 - δ' ≤ (Measure.pi μ).real {v | c + 1 ≤ (Finset.univ.filter (fun ρ : Fin r =>
      (1 - P16.eps1 ε') * P16.Zf ν V 1 ≤ P16.Yr L V (fun ij => v (T (ρ, ij))) ∧
      P16.Yr L V (fun ij => v (T (ρ, ij))) ≤ (1 + P16.eps1 ε') * P16.Zf ν V 1)).card} := by
  classical
  set Pv := Measure.pi (fun ij : Fin L × Fin (productSamples L ε') => approx ij.1)
  set G := {ξ : Fin L × Fin (productSamples L ε') → A | (1 - P16.eps1 ε') * P16.Zf ν V 1 ≤ P16.Yr L V ξ ∧
    P16.Yr L V ξ ≤ (1 + P16.eps1 ε') * P16.Zf ν V 1}
  have hp : 5 / 8 ≤ Pv.real G :=
    P16.approx_round hL (measurable_of_countable V) hV ε' hε' approx hap htv
  have hH := P16.rounds_hoeff Pv G G.to_countable.measurableSet hp c r hr δ' hδ' hc
  
  have hlaw : (Measure.pi μ).map (fun v (ρ : Fin r) (ij : Fin L × Fin (productSamples L ε')) => v (T (ρ, ij))) =
      Measure.pi (fun _ : Fin r => Pv) := by
    have h1 := pi_marg μ T hT
    have h2 := pi_curry (fun p : Fin r × (Fin L × Fin (productSamples L ε')) => μ (T p))
    have hcomp : (fun (v : Fin N → A) (ρ : Fin r) (ij : Fin L × Fin (productSamples L ε')) => v (T (ρ, ij))) =
        (fun (w : Fin r × (Fin L × Fin (productSamples L ε')) → A) (ρ : Fin r)
          (ij : Fin L × Fin (productSamples L ε')) => w (ρ, ij)) ∘
          (fun (v : Fin N → A) (p : Fin r × (Fin L × Fin (productSamples L ε'))) => v (T p)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), h1, h2]
    congr 1; funext ρ; congr 1; funext ij
    obtain ⟨i, j⟩ := ij
    exact hμ ρ i j
  set Bad := {ξ : Fin r → Fin L × Fin (productSamples L ε') → A | (∑ ρ, G.indicator (fun _ => (1:ℝ)) (ξ ρ)) ≤ c}
  set E := {v : Fin N → A | c + 1 ≤ (Finset.univ.filter (fun ρ : Fin r =>
      (1 - P16.eps1 ε') * P16.Zf ν V 1 ≤ P16.Yr L V (fun ij => v (T (ρ, ij))) ∧
      P16.Yr L V (fun ij => v (T (ρ, ij))) ≤ (1 + P16.eps1 ε') * P16.Zf ν V 1)).card}
  have hEc : Eᶜ = (fun v (ρ : Fin r) (ij : Fin L × Fin (productSamples L ε')) => v (T (ρ, ij))) ⁻¹' Bad := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, E, Bad]
    have hs : (∑ ρ : Fin r, G.indicator (fun _ => (1:ℝ)) (fun ij => v (T (ρ, ij)))) =
        ((Finset.univ.filter (fun ρ : Fin r => (fun ij => v (T (ρ, ij))) ∈ G)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro ρ _
      by_cases h : (fun ij => v (T (ρ, ij))) ∈ G <;> simp [Set.indicator, h]
    rw [hs]
    have : (Finset.univ.filter (fun ρ : Fin r => (fun ij => v (T (ρ, ij))) ∈ G)) =
        (Finset.univ.filter (fun ρ : Fin r =>
          (1 - P16.eps1 ε') * P16.Zf ν V 1 ≤ P16.Yr L V (fun ij => v (T (ρ, ij))) ∧
          P16.Yr L V (fun ij => v (T (ρ, ij))) ≤ (1 + P16.eps1 ε') * P16.Zf ν V 1)) := rfl
    rw [this]
    constructor
    · intro h; push Not at h; exact_mod_cast Nat.lt_succ_iff.1 h
    · intro h; push Not; exact Nat.lt_succ_iff.2 (by exact_mod_cast h)
  have hcomp := measureReal_add_measureReal_compl (μ := Measure.pi μ) (s := E) E.to_countable.measurableSet
  rw [probReal_univ] at hcomp
  have hbad : (Measure.pi μ).real Eᶜ ≤ δ' := by
    rw [hEc, ← real_map_preimage, hlaw]; exact hH
  linarith

end Est

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

lemma pf_rmax_nonneg (f : ℕ → ℝ) : ∀ N, 0 ≤ rmax f N
  | 0 => le_rfl
  | N + 1 => (pf_rmax_nonneg f N).trans (le_max_left _ _)

lemma pf_rmax_ge (f : ℕ → ℝ) : ∀ N, ∀ k < N, f k ≤ rmax f N
  | 0 => fun k hk => absurd hk (Nat.not_lt_zero _)
  | N + 1 => fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact (pf_rmax_ge f N k h).trans (le_max_left _ _)
    · subst h; exact le_max_right _ _

lemma pf_ceilg (x : ℝ) (hx : 0 ≤ x) : ceilg x = ⌈x⌉₊ := by
  unfold ceilg
  have h1 := Nat.floor_le hx
  by_cases h : (⌊x⌋₊ : ℝ) - x < 0
  · rw [if_pos h, Nat.floor_one]
    symm; rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · push_cast; linarith
    · push_cast; exact (Nat.lt_floor_add_one x).le
  · rw [if_neg h, Nat.floor_zero, add_zero]
    have : x = (⌊x⌋₊ : ℝ) := by linarith
    rw [this, Nat.ceil_natCast, Nat.floor_natCast]

section P
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma pf_eps : inp J h η ε δ q 1 = ε := inp_eps J h η ε δ q
lemma pf_del : inp J h η ε δ q 2 = δ := inp_del J h η ε δ q
lemma pf_tg : tg n (inp J h η ε δ q) = qtag q := inp_tag J h η ε δ q
lemma pf_cf (i : ℕ) (hi : i < n) : cf n (inp J h η ε δ q) i = qval q i := inp_q J h η ε δ q i hi
lemma pf_Jf (i j : ℕ) (hi : i < n) (hj : j < n) : Jf n (inp J h η ε δ q) i j = J ⟨i, hi⟩ ⟨j, hj⟩ :=
  inp_J J h η ε δ q i j hi hj

lemma pf_LL : 1 ≤ LLv n (inp J h η ε δ q) := by unfold LLv; omega
lemma pf_Lr : 1 ≤ Lr n (inp J h η ε δ q) := by unfold Lr; exact_mod_cast pf_LL J h η ε δ q
lemma pf_lam0 : 0 ≤ lamv n (inp J h η ε δ q) := by
  unfold lamv; have := pf_Lr J h η ε δ q
  have : 1 / Lr n (inp J h η ε δ q) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
  linarith
lemma pf_lam1 : lamv n (inp J h η ε δ q) < 1 := by
  unfold lamv; have := pf_Lr J h η ε δ q; have : 0 < 1 / Lr n (inp J h η ε δ q) := by positivity
  linarith

lemma pf_MS (hε : 0 < ε) : MSv n (inp J h η ε δ q) = productSamples (LLv n (inp J h η ε δ q)) (ε / 100) := by
  unfold MSv productSamples
  rw [pf_ceilg _ (by unfold msx; rw [pf_eps]; have := pf_Lr J h η ε δ q; positivity)]
  congr 1
  unfold msx Lr; rw [pf_eps]; ring

lemma pf_CM (hδ : 0 < δ) (hδ1 : δ < 1) :
    16 * Real.log (1 / (δ / 3)) ≤ (CMv n (inp J h η ε δ q) : ℝ) := by
  unfold CMv
  have hx : 0 ≤ cmx n (inp J h η ε δ q) := by
    unfold cmx; rw [pf_del]
    have : 0 ≤ Real.log (3 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    linarith
  rw [pf_ceilg _ hx]
  refine le_trans ?_ (Nat.le_ceil _)
  unfold cmx; rw [pf_del, one_div_div]; linarith

lemma pf_RR : RRv n (inp J h η ε δ q) = 2 * CMv n (inp J h η ε δ q) + 1 := by unfold RRv; ring

lemma pf_MSpos (hε : 0 < ε) : 0 < MSv n (inp J h η ε δ q) := by
  rw [pf_MS J h η ε δ q hε]; unfold productSamples
  apply Nat.ceil_pos.2
  have := pf_Lr J h η ε δ q
  unfold Lr at this
  positivity

lemma pf_epsp_pos (hε : 0 < ε) : 0 < epsp n (inp J h η ε δ q) := by
  unfold epsp; rw [pf_eps]
  have := pf_Lr J h η ε δ q
  have : (0:ℝ) < MSv n (inp J h η ε δ q) := by exact_mod_cast pf_MSpos J h η ε δ q hε
  positivity

lemma pf_epsp_le (hε : 0 < ε) (hε1 : ε < 1) :
    epsp n (inp J h η ε δ q) ≤ 1 / (8 * (baseSamples (LLv n (inp J h η ε δ q)) (ε / 100) : ℝ)) := by
  unfold epsp baseSamples
  rw [pf_eps, ← pf_MS J h η ε δ q hε]
  have hL := pf_Lr J h η ε δ q
  have hM : (0:ℝ) < MSv n (inp J h η ε δ q) := by exact_mod_cast pf_MSpos J h η ε δ q hε
  unfold Lr at hL ⊢
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (lt_of_lt_of_le one_pos hL) hM]

lemma pf_epsp_small (hε : 0 < ε) : epsp n (inp J h η ε δ q) ≤ ε / 1920 := by
  unfold epsp; rw [pf_eps]
  have hL := pf_Lr J h η ε δ q
  have hM : (1:ℝ) ≤ MSv n (inp J h η ε δ q) := by exact_mod_cast pf_MSpos J h η ε δ q hε
  apply div_le_div_of_nonneg_left hε.le (by norm_num)
  nlinarith

lemma pf_NA (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.log (6 / δ) * 6400 / (ε * ε) ≤ (NAv n (inp J h η ε δ q) : ℝ) ∧ 0 < NAv n (inp J h η ε δ q) := by
  unfold NAv; rw [pf_eps, pf_del]
  refine ⟨?_, by omega⟩
  push_cast
  exact (Nat.lt_floor_add_one _).le

lemma pf_bw (hε : 0 < ε) : bwv n (inp J h η ε δ q) = ε / 100 / 5 := by unfold bwv; rw [pf_eps]

lemma pf_bucket (hε : 0 < ε) (y : ℝ) (hy1 : -Lr n (inp J h η ε δ q) ≤ Real.log y)
    (hy2 : Real.log y ≤ Lr n (inp J h η ε δ q)) :
    bkv n (inp J h η ε δ q) y = ⌊(Real.log y + Lr n (inp J h η ε δ q)) / bwv n (inp J h η ε δ q)⌋₊ ∧
    ⌊(Real.log y + Lr n (inp J h η ε δ q)) / bwv n (inp J h η ε δ q)⌋₊ < NBKv n (inp J h η ε δ q) := by
  have hw : 0 < bwv n (inp J h η ε δ q) := by rw [pf_bw J h η ε δ q hε]; positivity
  have hle : (Real.log y + Lr n (inp J h η ε δ q)) / bwv n (inp J h η ε δ q) ≤
      (Lr n (inp J h η ε δ q) + Lr n (inp J h η ε δ q)) / bwv n (inp J h η ε δ q) :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  have hN : (Lr n (inp J h η ε δ q) + Lr n (inp J h η ε δ q)) / bwv n (inp J h η ε δ q) <
      (NBKv n (inp J h η ε δ q) : ℝ) := by
    unfold NBKv; push_cast
    have := Nat.lt_floor_add_one ((Lr n (inp J h η ε δ q) + Lr n (inp J h η ε δ q)) / bwv n (inp J h η ε δ q))
    linarith
  constructor
  · unfold bkv; rw [min_eq_left (by linarith)]
  · have h0 : 0 ≤ (Real.log y + Lr n (inp J h η ε δ q)) / bwv n (inp J h η ε δ q) :=
      div_nonneg (by linarith) hw.le
    exact (Nat.floor_lt h0).2 (by linarith)

end P

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

lemma pf_pcw_nonneg {M : ℕ} (η : ℝ) (hη : 0 ≤ η) (p : Bool) (c : ℝ) (σ : Spins M) :
    0 ≤ pathCycleWeight η p (fun _ => Field.finite c) σ := by
  unfold pathCycleWeight zeroCycleBase cycleWeight
  split_ifs <;> positivity

lemma pf_pcw_sum_pos {M : ℕ} (hM : 0 < M) (η : ℝ) (hη : 0 ≤ η) (p : Bool) (c : ℝ) :
    0 < ∑ σ : Spins M, pathCycleWeight η p (fun _ => Field.finite c) σ := by
  have hc : ∀ σ : Spins M, compatible (fun _ : Fin M => Field.finite c) σ := fun σ k => trivial
  have key : ∃ σ : Spins M, 0 < pathCycleWeight η p (fun _ => Field.finite c) σ := by
    by_cases h0 : η = 0
    · subst h0
      cases p
      · refine ⟨fun _ => false, ?_⟩
        unfold pathCycleWeight zeroCycleBase
        have hne : (fun _ : Fin M => false) ≠ fun _ => true := fun e => by
          have := congrFun e ⟨0, hM⟩; simp at this
        rw [if_pos rfl, if_pos (hc _), if_neg (by decide), Fintype.sum_bool, if_neg hne, if_pos rfl]
        positivity
      · refine ⟨oneJump false ⟨0, hM⟩, ?_⟩
        unfold pathCycleWeight zeroCycleBase
        rw [if_pos rfl, if_pos (hc _)]
        simp only [if_true]
        apply mul_pos _ (Real.exp_pos _)
        apply div_pos _ (by positivity)
        apply lt_of_lt_of_le (zero_lt_one)
        calc (1:ℝ) = if oneJump false ⟨0, hM⟩ = oneJump false (⟨0, hM⟩ : Fin M) then 1 else 0 := by simp
          _ ≤ ∑ r : Fin M, if oneJump false ⟨0, hM⟩ = oneJump false r then (1:ℝ) else 0 :=
              Finset.single_le_sum (f := fun r : Fin M => if oneJump false ⟨0, hM⟩ = oneJump false r then (1:ℝ) else 0)
                (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
          _ ≤ ∑ u : Bool, ∑ r : Fin M, if oneJump false ⟨0, hM⟩ = oneJump u r then (1:ℝ) else 0 := by
              rw [Fintype.sum_bool]
              have : 0 ≤ ∑ r : Fin M, (if oneJump false ⟨0, hM⟩ = oneJump true r then (1:ℝ) else 0) :=
                Finset.sum_nonneg (fun r _ => by split_ifs <;> norm_num)
              linarith
    · refine ⟨fun _ => false, ?_⟩
      unfold pathCycleWeight cycleWeight
      rw [if_neg h0, if_pos (hc _)]; positivity
  obtain ⟨σ, hσ⟩ := key
  exact lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => pf_pcw_nonneg η hη p c τ) (Finset.mem_univ σ))

lemma pf_finiteLaw_prob {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (w : B → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : 0 < ∑ x, w x) : IsProbabilityMeasure (finiteLaw (normalize w)) := by
  constructor
  unfold finiteLaw normalize
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.coe_smul, Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hw x) hs.le), ← Finset.sum_div, div_self hs.ne',
    ENNReal.ofReal_one]

lemma pf_spec_prob {M : ℕ} (hM : 0 < M) (η : ℝ) (hη : 0 ≤ η) (p : Bool) (c : ℝ) :
    IsProbabilityMeasure (specLaw (CycleParameters.parity (M := M) η p) (fun _ => Field.finite c)) := by
  unfold specLaw specProb specWeight
  exact pf_finiteLaw_prob _ (pf_pcw_nonneg η hη p c) (pf_pcw_sum_pos hM η hη p c)

lemma pf_Mpos (n : ℕ) (inpf : ℕ → ℝ) : 0 < Mv n inpf := by unfold Mv; omega

instance pf_baseL_prob (n : ℕ) (inpf : ℕ → ℝ) (cfa : ℕ → ℝ) : IsProbabilityMeasure (baseL n inpf cfa) := by
  unfold baseL systemBase
  have : ∀ i : Fin n, IsProbabilityMeasure (specLaw (Kc n inpf cfa i) (wc n inpf i)) := fun i =>
    pf_spec_prob (pf_Mpos n inpf) _ (abs_nonneg _) _ _
  infer_instance

lemma pf_W_abs {n M : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Spins M) :
    |cycleInteraction J s| ≤ (∑ i, ∑ j, |J i j|) / 2 := by
  unfold cycleInteraction
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (by norm_num)
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hsp : ∀ b : Bool, |spin b| = 1 := fun b => by cases b <;> simp [spin]
  have hk : ∀ i j, |∑ k, spin (s i k) * spin (s j k)| ≤ M := fun i j => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, hsp, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [abs_mul, abs_of_pos (by positivity)]
  calc 1 / (2 * (M:ℝ)) * |∑ i, ∑ j, J i j * ∑ k, spin (s i k) * spin (s j k)|
      ≤ 1 / (2 * (M:ℝ)) * ∑ i, ∑ j, |J i j| * M := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk i j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |J i j|) / 2 := by
        rw [show ∑ i, ∑ j, |J i j| * (M:ℝ) = (∑ i, ∑ j, |J i j|) * M by simp [Finset.sum_mul]]
        field_simp

section Q
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma pf_rowsum (i : Fin n) : ∑ j, |J i j| = rsv n (inp J h η ε δ q) i.val n := by
  unfold rsv
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl; intro j _
  rw [pf_Jf J h η ε δ q i.val j.val i.isLt j.isLt]

lemma pf_W_le {M : ℕ} (s : Fin n → Spins M) : |cycleInteraction J s| ≤ Lr n (inp J h η ε δ q) := by
  refine (pf_W_abs J s).trans ?_
  have hr : ∀ i : Fin n, ∑ j, |J i j| ≤ rnv n (inp J h η ε δ q) := fun i => by
    rw [pf_rowsum J h η ε δ q i]; unfold rnv
    exact pf_rmax_ge (fun k => rsv n (inp J h η ε δ q) k n) n i.val i.isLt
  have hs : ∑ i, ∑ j, |J i j| ≤ n * rnv n (inp J h η ε δ q) := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hr i)
    simpa using this
  have h0 : 0 ≤ rnv n (inp J h η ε δ q) := pf_rmax_nonneg _ _
  have hL : (n : ℝ) * rnv n (inp J h η ε δ q) < Lr n (inp J h η ε δ q) := by
    unfold Lr LLv; push_cast; exact Nat.lt_floor_add_one _
  have : 0 ≤ (n : ℝ) * rnv n (inp J h η ε δ q) := by positivity
  linarith

lemma pf_V_le {M : ℕ} (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s : Fin n → Spins M) :
    |c * cycleInteraction J s| ≤ (LLv n (inp J h η ε δ q) : ℝ) := by
  rw [abs_mul, abs_of_nonneg hc0]
  have := pf_W_le J h η ε δ q s
  have h1 : 0 ≤ |cycleInteraction J s| := abs_nonneg _
  have : c * |cycleInteraction J s| ≤ |cycleInteraction J s| := by nlinarith
  unfold Lr at *; linarith

end Q

section Conv
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma pf_Wv_ch (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (ω : Tape) :
    Wv n (inp J h η ε δ q) (chFin n (inp J h η ε δ q) cfa sc ω t) =
      cycleInteraction J (chSpins n (inp J h η ε δ q) cfa sc t ω) := by
  unfold Wv cycleInteraction
  have hs : ∀ (i : Fin n) (k : Fin (Mv n (inp J h η ε δ q))),
      spin (chSpins n (inp J h η ε δ q) cfa sc t ω i k) = chFin n (inp J h η ε δ q) cfa sc ω t i k :=
    fun i k => (chFin_spin n _ cfa sc t ω i k i.isLt k.isLt).symm
  simp only [Finset.sum_range, hs]
  have hJ : ∀ i j : Fin n, Jf n (inp J h η ε δ q) i j = J i j := fun i j => pf_Jf J h η ε δ q i j i.isLt j.isLt
  simp only [hJ]
  ring

lemma pf_MSG_ch (cfa : ℕ → ℝ) (sc : ℝ) (t : ℕ) (ω : Tape) :
    MSGv n (inp J h η ε δ q) (chFin n (inp J h η ε δ q) cfa sc ω t) =
      msgS n (inp J h η ε δ q) (chSpins n (inp J h η ε δ q) cfa sc t ω) := by
  unfold MSGv msgS
  rw [Finset.prod_range]
  apply Finset.prod_congr rfl; intro i _
  have h0 : 0 < Mv n (inp J h η ε δ q) := pf_Mpos _ _
  rw [chFin_spin n _ cfa sc t ω i 0 i.isLt h0]
  rfl

lemma pf_ind_partition : ind0 (tg n (inp J h η ε δ .partition)) = 1 ∧ ind2 (tg n (inp J h η ε δ .partition)) = 0 := by
  rw [pf_tg]; simp [qtag, ind0, ind2]
lemma pf_ind_xs (S : Finset (Fin n)) :
    ind0 (tg n (inp J h η ε δ (.xSubset S))) = 0 ∧ ind2 (tg n (inp J h η ε δ (.xSubset S))) = 0 := by
  rw [pf_tg]; simp [qtag, ind0, ind2]
lemma pf_ind_pauli (P : Fin n → Pauli) :
    ind0 (tg n (inp J h η ε δ (.pauli P))) = 0 ∧ ind2 (tg n (inp J h η ε δ (.pauli P))) = 1 := by
  rw [pf_tg]; simp [qtag, ind0, ind2]; norm_num

end Conv

section Reim
variable (n : ℕ) (inpf : ℕ → ℝ)

lemma pf_yz0 (h2 : ind2 (tg n inpf) = 0) (i : ℕ) : yv n inpf i = 0 ∧ zv n inpf i = 0 := by
  unfold yv zv; rw [h2]; simp

lemma pf_reim_one (hy : ∀ i, yv n inpf i = 0) : ∀ m, reim n inpf m = (1, 0)
  | 0 => rfl
  | m + 1 => by simp only [reim, pf_reim_one hy m, hy m]; simp

lemma pf_reim_norm (hy : ∀ i, yv n inpf i = 0 ∨ yv n inpf i = 1) :
    ∀ m, (reim n inpf m).1 ^ 2 + (reim n inpf m).2 ^ 2 = 1
  | 0 => by simp [reim]
  | m + 1 => by
    have ih := pf_reim_norm hy m
    simp only [reim]
    rcases hy m with h | h <;> rw [h] <;> nlinarith [ih]

lemma pf_c1v : c1v n inpf = (lamv n inpf - 1) * ind2 (tg n inpf) + 1 := rfl

end Reim

section Pauli
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ)

lemma pf_pauli_yz (P : Fin n → Pauli) (i : ℕ) :
    (yv n (inp J h η ε δ (.pauli P)) i = 0 ∨ yv n (inp J h η ε δ (.pauli P)) i = 1) ∧
      0 ≤ zv n (inp J h η ε δ (.pauli P)) i ∧ zv n (inp J h η ε δ (.pauli P)) i ≤ 1 := by
  have h2 := (pf_ind_pauli J h η ε δ P).2
  by_cases hi : i < n
  · unfold yv zv
    rw [h2, pf_cf J h η ε δ _ i hi]
    simp only [qval, dif_pos hi]
    cases P ⟨i, hi⟩ <;> simp [pauliCode] <;> norm_num
  · have hc : cf n (inp J h η ε δ (.pauli P)) i = 0 := by
      unfold cf; apply inp_beyond; simp [qlen]; omega
    unfold yv zv; rw [hc]; simp

end Pauli

lemma pf_msg_abs (n : ℕ) (inpf : ℕ → ℝ) (hz : ∀ i, 0 ≤ zv n inpf i ∧ zv n inpf i ≤ 1)
    (s : Fin n → Spins (Mv n inpf)) : |msgS n inpf s| ≤ 1 := by
  unfold msgS
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun i _ => abs_nonneg _)
  intro i _
  obtain ⟨h0, h1⟩ := hz i.val
  cases (s i ⟨0, by unfold Mv; omega⟩) <;> simp [spin] <;> rw [abs_le] <;> constructor <;> linarith

lemma pf_msg_one (n : ℕ) (inpf : ℕ → ℝ) (hz : ∀ i, zv n inpf i = 0) (s : Fin n → Spins (Mv n inpf)) :
    msgS n inpf s = 1 := by
  unfold msgS; simp [hz]

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

lemma pf_mr (B a b c d : ℕ) (hb : b < B) (hd : d < B) (h : a * B + b = c * B + d) : a = c ∧ b = d := by
  have h1 := congrArg (· % B) h
  simp only [Nat.mul_comm a B, Nat.mul_comm c B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h1
  subst h1
  refine ⟨?_, rfl⟩
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hb
  exact Nat.eq_of_mul_eq_mul_right hB (by omega)

lemma pf_lt_mul (x y B : ℕ) (hy : y < B) : x * B + y < (x + 1) * B := by
  rw [Nat.succ_mul]; omega

section Idx
variable (n : ℕ) (inpf : ℕ → ℝ)

lemma pf_idx_lt (e rho stg js : ℕ) (he : e ≤ 1) (hrho : rho < RRv n inpf) (hstg : stg < LLv n inpf)
    (hjs : js < MSv n inpf) : idxEL n inpf e rho stg js < NEL n inpf := by
  unfold idxEL NEL
  set R := RRv n inpf; set L := LLv n inpf; set m := MSv n inpf
  have h1 := pf_lt_mul ((e * R + rho) * L + stg) js m hjs
  have h2 : (e * R + rho) * L + stg + 1 ≤ (e * R + rho + 1) * L := by
    have := pf_lt_mul (e * R + rho) stg L hstg; omega
  have h3 : e * R + rho + 1 ≤ 2 * R := by
    have : e * R ≤ R := by nlinarith
    omega
  calc ((e * R + rho) * L + stg) * m + js < ((e * R + rho) * L + stg + 1) * m := h1
    _ ≤ (e * R + rho + 1) * L * m := Nat.mul_le_mul_right _ h2
    _ ≤ (2 * R) * L * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
    _ = 2 * (R * (L * m)) := by ring

lemma pf_idx_inj (e : ℕ) (r1 s1 j1 r2 s2 j2 : ℕ) (hs1 : s1 < LLv n inpf) (hs2 : s2 < LLv n inpf)
    (hj1 : j1 < MSv n inpf) (hj2 : j2 < MSv n inpf)
    (h : idxEL n inpf e r1 s1 j1 = idxEL n inpf e r2 s2 j2) : r1 = r2 ∧ s1 = s2 ∧ j1 = j2 := by
  unfold idxEL at h
  obtain ⟨h1, h2⟩ := pf_mr _ _ _ _ _ hj1 hj2 h
  obtain ⟨h3, h4⟩ := pf_mr _ _ _ _ _ hs1 hs2 h1
  exact ⟨by omega, h4, h2⟩

lemma pf_elE (e rho stg js : ℕ) (hrho : rho < RRv n inpf) (hstg : stg < LLv n inpf)
    (hjs : js < MSv n inpf) : elE n inpf (idxEL n inpf e rho stg js) = e := by
  unfold elE idxEL
  set R := RRv n inpf; set L := LLv n inpf; set m := MSv n inpf
  have hlt : (rho * L + stg) * m + js < R * (L * m) := by
    have h1 := pf_lt_mul (rho * L + stg) js m hjs
    have h2 : rho * L + stg + 1 ≤ (rho + 1) * L := by have := pf_lt_mul rho stg L hstg; omega
    have h3 : (rho + 1) * L * m ≤ R * L * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrho)
    calc (rho * L + stg) * m + js < (rho * L + stg + 1) * m := h1
      _ ≤ (rho + 1) * L * m := Nat.mul_le_mul_right _ h2
      _ ≤ R * L * m := h3
      _ = R * (L * m) := by ring
  have hpos : 0 < R * (L * m) := lt_of_le_of_lt (Nat.zero_le _) hlt
  have : ((e * R + rho) * L + stg) * m + js = ((rho * L + stg) * m + js) + e * (R * (L * m)) := by ring
  rw [this, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

lemma pf_elStg (e rho stg js : ℕ) (hstg : stg < LLv n inpf) (hjs : js < MSv n inpf) :
    elStg n inpf (idxEL n inpf e rho stg js) = stg := by
  unfold elStg idxEL
  have hm : 0 < MSv n inpf := lt_of_le_of_lt (Nat.zero_le _) hjs
  rw [Nat.mul_comm _ (MSv n inpf), show MSv n inpf * ((e * RRv n inpf + rho) * LLv n inpf + stg) + js =
    js + ((e * RRv n inpf + rho) * LLv n inpf + stg) * MSv n inpf by ring,
    Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hjs, zero_add,
    show (e * RRv n inpf + rho) * LLv n inpf + stg = stg + (e * RRv n inpf + rho) * LLv n inpf by ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hstg]

def cfE (e : ℕ) : ℕ → ℝ := if e = 0 then flv n inpf else fun _ => 0

lemma pf_cfC_el (e rho stg js : ℕ) (he : e ≤ 1) (hrho : rho < RRv n inpf) (hstg : stg < LLv n inpf)
    (hjs : js < MSv n inpf) :
    cfC n inpf (idxEL n inpf e rho stg js) = cfE n inpf e ∧
      scC n inpf (idxEL n inpf e rho stg js) = (stg : ℝ) * ceV n inpf e * (1 / Lr n inpf) := by
  have hlt := pf_idx_lt n inpf e rho stg js he hrho hstg hjs
  unfold cfC scC cfE
  rw [if_pos hlt, if_pos hlt, pf_elE n inpf e rho stg js hrho hstg hjs, pf_elStg n inpf e rho stg js hstg hjs]
  exact ⟨rfl, rfl⟩

lemma pf_cfC_mn (a : ℕ) : cfC n inpf (NEL n inpf + a) = flv n inpf ∧ scC n inpf (NEL n inpf + a) = lamv n inpf := by
  unfold cfC scC
  rw [if_neg (by omega), if_neg (by omega)]
  exact ⟨rfl, rfl⟩

end Idx

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

lemma pf_Yr_bounds {A : Type} (L m : ℕ) (hL : 1 ≤ L) (hm : 0 < m) (V : A → ℝ) (hV : ∀ x, |V x| ≤ (L : ℝ))
    (ξ : Fin L × Fin m → A) :
    Real.exp (-(L : ℝ)) ≤ P16.Yr L V ξ ∧ P16.Yr L V ξ ≤ Real.exp (L : ℝ) := by
  unfold P16.Yr
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hf : ∀ x, Real.exp (-1) ≤ Real.exp (V x / L) ∧ Real.exp (V x / L) ≤ Real.exp 1 := fun x => by
    have := abs_le.1 (hV x)
    constructor <;> apply Real.exp_le_exp.2
    · rw [le_div_iff₀ hL0]; linarith
    · rw [div_le_iff₀ hL0]; linarith
  have havg : ∀ i : Fin L, Real.exp (-1) ≤ (∑ j : Fin m, Real.exp (V (ξ (i, j)) / L)) / m ∧
      (∑ j : Fin m, Real.exp (V (ξ (i, j)) / L)) / m ≤ Real.exp 1 := fun i => by
    have s1 : ∑ _j : Fin m, Real.exp (-1) ≤ ∑ j : Fin m, Real.exp (V (ξ (i, j)) / L) :=
      Finset.sum_le_sum fun j _ => (hf _).1
    have s2 : ∑ j : Fin m, Real.exp (V (ξ (i, j)) / L) ≤ ∑ _j : Fin m, Real.exp 1 :=
      Finset.sum_le_sum fun j _ => (hf _).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
    constructor
    · rw [le_div_iff₀ hm0]; linarith
    · rw [div_le_iff₀ hm0]; linarith
  constructor
  · calc Real.exp (-(L : ℝ)) = ∏ _i : Fin L, Real.exp (-1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => (havg i).1)
  · calc _ ≤ ∏ _i : Fin L, Real.exp 1 :=
          Finset.prod_le_prod (fun i _ => le_trans (Real.exp_pos _).le (havg i).1) (fun i _ => (havg i).2)
      _ = Real.exp (L : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf

lemma pf_sum_fiber (S : Finset ℕ) (g : ℕ → ℕ) (b : ℕ) :
    ∑ b' ∈ Finset.range (b + 1), (S.filter (fun x => g x = b')).card = (S.filter (fun x => g x ≤ b)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.range (b + 1))
    (fun x hx => by simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio] at hx ⊢; omega)]
  apply Finset.sum_congr rfl
  intro b' hb'
  rw [Finset.mem_range] at hb'
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h'; exact ⟨by omega, h'⟩
  · intro h'; exact h'.2

lemma pf_card_fin (r : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun ρ : Fin r => P ρ.val)).card = ((Finset.range r).filter P).card := by
  apply Finset.card_nbij (fun ρ => ρ.val)
  · intro ρ hρ
    rw [Finset.mem_coe, Finset.mem_filter] at hρ
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨ρ.isLt, hρ.2⟩
  · intro a _ b _ hab; exact Fin.ext hab
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx.2⟩

section Ev
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma pf_Ev_bounds (hε : 0 < ε) (Wc : ℕ → ℝ) (e : ℕ) (Z e1 : ℝ) (hZ : 0 < Z) (he1 : e1 < 1)
    (hY : ∀ rho < RRv n (inp J h η ε δ q), Real.exp (-Lr n (inp J h η ε δ q)) ≤ Yv n (inp J h η ε δ q) Wc e rho ∧
      Yv n (inp J h η ε δ q) Wc e rho ≤ Real.exp (Lr n (inp J h η ε δ q)))
    (hgood : CMv n (inp J h η ε δ q) + 1 ≤ (Finset.univ.filter (fun ρ : Fin (RRv n (inp J h η ε δ q)) =>
      (1 - e1) * Z ≤ Yv n (inp J h η ε δ q) Wc e ρ.val ∧ Yv n (inp J h η ε δ q) Wc e ρ.val ≤ (1 + e1) * Z)).card) :
    (1 - e1) * Z * Real.exp (-bwv n (inp J h η ε δ q)) ≤ Ev n (inp J h η ε δ q) Wc e ∧
      Ev n (inp J h η ε δ q) Wc e ≤ (1 + e1) * Z := by
  classical
  set I := inp J h η ε δ q
  set Y : Fin (RRv n I) → ℝ := fun ρ => Yv n I Wc e ρ.val
  have hw : 0 < bwv n I := by rw [pf_bw J h η ε δ q hε]; positivity
  have hlog : ∀ ρ : Fin (RRv n I), -Lr n I ≤ Real.log (Y ρ) ∧ Real.log (Y ρ) ≤ Lr n I := fun ρ => by
    obtain ⟨a, b⟩ := hY ρ.val ρ.isLt
    have hp : 0 < Y ρ := lt_of_lt_of_le (Real.exp_pos _) a
    constructor
    · rw [Real.le_log_iff_exp_le hp]; exact a
    · rw [Real.log_le_iff_le_exp hp]; exact b
  have hYpos : ∀ ρ, 0 < Y ρ := fun ρ => lt_of_lt_of_le (Real.exp_pos _) (hY ρ.val ρ.isLt).1
  have hbk := fun ρ : Fin (RRv n I) => pf_bucket J h η ε δ q hε (Y ρ) (hlog ρ).1 (hlog ρ).2
  have hob := P16.out_bounds (RRv n I) (CMv n I) (pf_RR J h η ε δ q) Y (Lr n I) (bwv n I) Z e1 hw hZ he1 hYpos
    (fun ρ => by linarith [(hlog ρ).1]) (NBKv n I) (fun ρ => (hbk ρ).2) hgood
  
  have hans : ansv n I Wc e = (P16.ansB (fun ρ => ⌊(Real.log (Y ρ) + Lr n I) / bwv n I⌋₊) (NBKv n I)
      (CMv n I + 1) : ℝ) := by
    unfold ansv P16.ansB P16.Fc
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl
    intro b _
    have hcnt : ∑ b' ∈ Finset.range (b + 1), cntv n I Wc e b' =
        (((Finset.range (RRv n I)).filter (fun rho => bkv n I (Yv n I Wc e rho) ≤ b)).card : ℝ) := by
      unfold cntv
      rw [← pf_sum_fiber]; push_cast; rfl
    have hfc : (Finset.univ.filter (fun ρ : Fin (RRv n I) => ⌊(Real.log (Y ρ) + Lr n I) / bwv n I⌋₊ ≤ b)).card =
        ((Finset.range (RRv n I)).filter (fun rho => bkv n I (Yv n I Wc e rho) ≤ b)).card := by
      rw [← pf_card_fin]
      congr 1; apply Finset.filter_congr; intro ρ _
      rw [(hbk ρ).1]
    rw [hcnt, ← hfc]
    by_cases hc : (Finset.univ.filter (fun ρ : Fin (RRv n I) => ⌊(Real.log (Y ρ) + Lr n I) / bwv n I⌋₊ ≤ b)).card <
        CMv n I + 1
    · rw [if_pos hc, if_pos]; have : ((Finset.univ.filter (fun ρ : Fin (RRv n I) =>
        ⌊(Real.log (Y ρ) + Lr n I) / bwv n I⌋₊ ≤ b)).card : ℝ) < CMv n I + 1 := by exact_mod_cast hc
      linarith
    · rw [if_neg hc, if_neg]; push Not at hc ⊢
      have : (CMv n I : ℝ) + 1 ≤ ((Finset.univ.filter (fun ρ : Fin (RRv n I) =>
        ⌊(Real.log (Y ρ) + Lr n I) / bwv n I⌋₊ ≤ b)).card : ℝ) := by exact_mod_cast hc
      linarith
  unfold Ev
  rw [hans]
  exact hob

end Ev

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

section Est7
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma pf_ind2_01 : ind2 (tg n (inp J h η ε δ q)) = 0 ∨ ind2 (tg n (inp J h η ε δ q)) = 1 := by
  cases q with
  | partition => exact Or.inl (pf_ind_partition J h η ε δ).2
  | xSubset S => exact Or.inl (pf_ind_xs J h η ε δ S).2
  | pauli P => exact Or.inr (pf_ind_pauli J h η ε δ P).2

lemma pf_ceV_bounds (e : ℕ) : 0 ≤ ceV n (inp J h η ε δ q) e ∧ ceV n (inp J h η ε δ q) e ≤ 1 := by
  unfold ceV
  split_ifs
  · rw [pf_c1v]
    have h0 := pf_lam0 J h η ε δ q
    have h1 := pf_lam1 J h η ε δ q
    rcases pf_ind2_01 J h η ε δ q with h2 | h2 <;> rw [h2] <;> constructor <;> linarith
  · exact ⟨zero_le_one, le_rfl⟩

lemma pf_scale_bounds (e stg : ℕ) (hstg : stg < LLv n (inp J h η ε δ q)) :
    0 ≤ (stg : ℝ) * ceV n (inp J h η ε δ q) e * (1 / Lr n (inp J h η ε δ q)) ∧
      (stg : ℝ) * ceV n (inp J h η ε δ q) e * (1 / Lr n (inp J h η ε δ q)) ≤ lamv n (inp J h η ε δ q) := by
  obtain ⟨c0, c1⟩ := pf_ceV_bounds J h η ε δ q e
  have hL := pf_Lr J h η ε δ q
  have hs : (stg : ℝ) + 1 ≤ Lr n (inp J h η ε δ q) := by
    unfold Lr; exact_mod_cast hstg
  have hs0 : (0 : ℝ) ≤ stg := Nat.cast_nonneg _
  constructor
  · positivity
  · unfold lamv
    have hLp : 0 < Lr n (inp J h η ε δ q) := by linarith
    rw [show (stg : ℝ) * ceV n (inp J h η ε δ q) e * (1 / Lr n (inp J h η ε δ q)) =
      (stg * ceV n (inp J h η ε δ q) e) / Lr n (inp J h η ε δ q) by ring,
      show 1 - 1 / Lr n (inp J h η ε δ q) = (Lr n (inp J h η ε δ q) - 1) / Lr n (inp J h η ε δ q) by
        field_simp]
    apply div_le_div_of_nonneg_right _ hLp.le
    nlinarith

lemma pf_cfE_01 (hfl : ∀ i < n, flv n (inp J h η ε δ q) i = 0 ∨ flv n (inp J h η ε δ q) i = 1) (e : ℕ) :
    ∀ i < n, cfE n (inp J h η ε δ q) e i = 0 ∨ cfE n (inp J h η ε δ q) e i = 1 := by
  intro i hi
  unfold cfE
  split_ifs
  · exact hfl i hi
  · exact Or.inl rfl

lemma pf_est_event (hn : 0 < n) (hJ : J.IsSymm) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (htv0 : ∀ cfa : ℕ → ℝ, (∀ i < n, cfa i = 0 ∨ cfa i = 1) → ∀ sc : ℝ, 0 ≤ sc →
      sc ≤ lamv n (inp J h η ε δ q) →
      tv (systemRun (Kc n (inp J h η ε δ q) cfa) (wc n (inp J h η ε δ q)) J sc
          (baseL n (inp J h η ε δ q) cfa) (TTv n (inp J h η ε δ q)))
        (systemTilt (Kc n (inp J h η ε δ q) cfa) (wc n (inp J h η ε δ q)) J sc) ≤ epsp n (inp J h η ε δ q))
    (hfl : ∀ i < n, flv n (inp J h η ε δ q) i = 0 ∨ flv n (inp J h η ε δ q) i = 1)
    (τ : ℕ → ℕ) (Nt : ℕ) (hN : NEL n (inp J h η ε δ q) ≤ Nt) (e : ℕ) (he : e ≤ 1) :
    1 - δ / 3 ≤ (Measure.pi (fun c : Fin Nt => tapeLaw.map (chSpins n (inp J h η ε δ q)
        (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c)))).real
      {v | (1 - ε / 100) * Zc (inp J h η ε δ q) J (cfE n (inp J h η ε δ q) e) (ceV n (inp J h η ε δ q) e) ≤
          Ev n (inp J h η ε δ q) (fun c => if hc : c < Nt then cycleInteraction J (v ⟨c, hc⟩) else 0) e ∧
        Ev n (inp J h η ε δ q) (fun c => if hc : c < Nt then cycleInteraction J (v ⟨c, hc⟩) else 0) e ≤
          (1 + ε / 100) * Zc (inp J h η ε δ q) J (cfE n (inp J h η ε δ q) e) (ceV n (inp J h η ε δ q) e)} := by
  classical
  have hMS := pf_MS J h η ε δ q hε
  have hcE := pf_cfE_01 J h η ε δ q hfl e
  obtain ⟨ce0, ce1⟩ := pf_ceV_bounds J h η ε δ q e
  have hε' : 0 < ε / 100 ∧ ε / 100 < 1 := ⟨by positivity, by linarith⟩
  have hTlt : ∀ p : Fin (RRv n (inp J h η ε δ q)) × (Fin (LLv n (inp J h η ε δ q)) ×
      Fin (productSamples (LLv n (inp J h η ε δ q)) (ε / 100))),
      idxEL n (inp J h η ε δ q) e p.1 p.2.1 p.2.2 < Nt := fun p =>
    lt_of_lt_of_le (pf_idx_lt n (inp J h η ε δ q) e _ _ _ he p.1.isLt p.2.1.isLt
      (by rw [hMS]; exact p.2.2.isLt)) hN
  let T : Fin (RRv n (inp J h η ε δ q)) × (Fin (LLv n (inp J h η ε δ q)) ×
      Fin (productSamples (LLv n (inp J h η ε δ q)) (ε / 100))) → Fin Nt :=
    fun p => ⟨idxEL n (inp J h η ε δ q) e p.1 p.2.1 p.2.2, hTlt p⟩
  have hT : Function.Injective T := by
    intro p1 p2 h12
    have hv : idxEL n (inp J h η ε δ q) e p1.1 p1.2.1 p1.2.2 = idxEL n (inp J h η ε δ q) e p2.1 p2.2.1 p2.2.2 :=
      congrArg Fin.val h12
    obtain ⟨a, b, c⟩ := pf_idx_inj n (inp J h η ε δ q) e _ _ _ _ _ _ p1.2.1.isLt p2.2.1.isLt
      (by rw [hMS]; exact p1.2.2.isLt) (by rw [hMS]; exact p2.2.2.isLt) hv
    obtain ⟨r1, s1, j1⟩ := p1
    obtain ⟨r2, s2, j2⟩ := p2
    simp only at a b c
    rw [Fin.ext a, Fin.ext b, Fin.ext c]
  let sc : Fin (LLv n (inp J h η ε δ q)) → ℝ := fun i =>
    (i.val : ℝ) * ceV n (inp J h η ε δ q) e * (1 / Lr n (inp J h η ε δ q))
  let ap : Fin (LLv n (inp J h η ε δ q)) → Measure (Fin n → Spins (Mv n (inp J h η ε δ q))) :=
    fun i => tapeLaw.map (chSpins n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e) (sc i) 0)
  have hap : ∀ i, IsProbabilityMeasure (ap i) := fun i =>
    Measure.isProbabilityMeasure_map (chSpins_meas n (inp J h η ε δ q) _ _ _).aemeasurable
  have hμ : ∀ c : Fin Nt, IsProbabilityMeasure (tapeLaw.map (chSpins n (inp J h η ε δ q)
        (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c))) := fun c =>
    Measure.isProbabilityMeasure_map (chSpins_meas n (inp J h η ε δ q) _ _ _).aemeasurable
  have hap_eq : ∀ i, ap i = systemRun (Kc n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e)) (wc n (inp J h η ε δ q)) J
      (sc i) (baseL n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e)) (TTv n (inp J h η ε δ q)) := fun i =>
    (chain_law n hn J hJ h η ε δ q _ hcE (sc i) 0).2
  set V : (Fin n → Spins (Mv n (inp J h η ε δ q))) → ℝ := fun s => ceV n (inp J h η ε δ q) e * cycleInteraction J s
    with hVdef
  have hV : ∀ s, |V s| ≤ (LLv n (inp J h η ε δ q) : ℝ) := fun s => pf_V_le J h η ε δ q _ ce0 ce1 s
  have htv : ∀ i : Fin (LLv n (inp J h η ε δ q)),
      tv (ap i) (P16.stageM (baseL n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e)) (LLv n (inp J h η ε δ q)) V i) ≤
        1 / (8 * (baseSamples (LLv n (inp J h η ε δ q)) (ε / 100) : ℝ)) := by
    intro i
    have hst : P16.stageM (baseL n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e)) (LLv n (inp J h η ε δ q)) V i =
        systemTilt (Kc n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e)) (wc n (inp J h η ε δ q)) J (sc i) := by
      unfold P16.stageM systemTilt
      congr 1
      funext s
      simp only [hVdef, sc, Lr]
      ring
    rw [hap_eq, hst]
    obtain ⟨s0, s1⟩ := pf_scale_bounds J h η ε δ q e i.val i.isLt
    exact (htv0 _ hcE (sc i) s0 s1).trans (pf_epsp_le J h η ε δ q hε hε1)
  have hμT : ∀ ρ i j, tapeLaw.map (chSpins n (inp J h η ε δ q) (cfC n (inp J h η ε δ q) (T (ρ, (i, j))))
      (scC n (inp J h η ε δ q) (T (ρ, (i, j)))) (τ (T (ρ, (i, j))))) = ap i := by
    intro ρ i j
    have hTv : ((T (ρ, (i, j)) : Fin Nt) : ℕ) = idxEL n (inp J h η ε δ q) e ρ i j := rfl
    obtain ⟨h1, h2⟩ := pf_cfC_el n (inp J h η ε δ q) e ρ i j he ρ.isLt i.isLt (by rw [hMS]; exact j.isLt)
    rw [hTv, h1, h2, hap_eq, (chain_law n hn J hJ h η ε δ q _ hcE _ _).2]
    rfl
  have hcCM := pf_CM J h η ε δ q hδ hδ1
  have hmain := est_prob (baseL n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e)) (LLv n (inp J h η ε δ q))
    (pf_LL J h η ε δ q) V hV (ε / 100) hε' ap htv (CMv n (inp J h η ε δ q)) (RRv n (inp J h η ε δ q))
    (pf_RR J h η ε δ q) (δ / 3) (by positivity) hcCM Nt
    (fun c : Fin Nt => tapeLaw.map (chSpins n (inp J h η ε δ q)
        (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c))) T hT hμT
  refine hmain.trans (measureReal_mono ?_)
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv ⊢
  
  have hYeq : ∀ ρ : Fin (RRv n (inp J h η ε δ q)), P16.Yr (LLv n (inp J h η ε δ q)) V (fun ij => v (T (ρ, ij))) =
      Yv n (inp J h η ε δ q) (fun c => if hc : c < Nt then cycleInteraction J (v ⟨c, hc⟩) else 0) e ρ.val := by
    intro ρ
    unfold Yv P16.Yr
    rw [Finset.prod_range]
    apply Finset.prod_congr rfl
    intro i _
    rw [hMS, Finset.sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    show _ = Real.exp ((if hc : idxEL n (inp J h η ε δ q) e ρ i j < Nt then
      cycleInteraction J (v ⟨idxEL n (inp J h η ε δ q) e ρ i j, hc⟩) else 0) *
        ceV n (inp J h η ε δ q) e * (1 / Lr n (inp J h η ε δ q)))
    rw [dif_pos (hTlt (ρ, (i, j)))]
    congr 1
    simp only [hVdef, Lr]
    ring
  have hZ : P16.Zf (baseL n (inp J h η ε δ q) (cfE n (inp J h η ε δ q) e)) V 1 =
      Zc (inp J h η ε δ q) J (cfE n (inp J h η ε δ q) e) (ceV n (inp J h η ε δ q) e) := by
    unfold P16.Zf Zc
    simp only [hVdef, one_mul]
  simp only [hYeq, hZ] at hv
  have hZpos : 0 < Zc (inp J h η ε δ q) J (cfE n (inp J h η ε δ q) e) (ceV n (inp J h η ε δ q) e) := by
    rw [← hZ]
    unfold P16.Zf
    exact P16.exp_int_pos _ _ (measurable_of_countable _) (LLv n (inp J h η ε δ q))
      (fun s => by rw [one_mul]; exact hV s)
  have hb := P16.eps1_bounds (ε / 100) hε'
  have hY : ∀ rho < RRv n (inp J h η ε δ q), Real.exp (-Lr n (inp J h η ε δ q)) ≤
      Yv n (inp J h η ε δ q) (fun c => if hc : c < Nt then cycleInteraction J (v ⟨c, hc⟩) else 0) e rho ∧
      Yv n (inp J h η ε δ q) (fun c => if hc : c < Nt then cycleInteraction J (v ⟨c, hc⟩) else 0) e rho ≤
        Real.exp (Lr n (inp J h η ε δ q)) := by
    intro rho hrho
    have := pf_Yr_bounds (LLv n (inp J h η ε δ q)) (productSamples (LLv n (inp J h η ε δ q)) (ε / 100))
      (pf_LL J h η ε δ q) (by rw [← hMS]; exact pf_MSpos J h η ε δ q hε) V hV (fun ij => v (T (⟨rho, hrho⟩, ij)))
    rw [hYeq] at this
    exact this
  obtain ⟨lo, hi⟩ := pf_Ev_bounds J h η ε δ q hε _ e _ _ hZpos hb.2.1 hY hv
  rw [pf_bw J h η ε δ q hε] at lo
  have har := P16.eps_arith (ε / 100) hε'
  constructor
  · calc (1 - ε / 100) * Zc (inp J h η ε δ q) J (cfE n (inp J h η ε δ q) e) (ceV n (inp J h η ε δ q) e)
        ≤ (1 - P16.eps1 (ε / 100)) * Real.exp (-(ε / 100 / 5)) *
          Zc (inp J h η ε δ q) J (cfE n (inp J h η ε δ q) e) (ceV n (inp J h η ε δ q) e) :=
          mul_le_mul_of_nonneg_right har hZpos.le
      _ = _ := by ring
      _ ≤ _ := lo
  · refine hi.trans (mul_le_mul_of_nonneg_right ?_ hZpos.le)
    linarith [hb.2.2]

end Est7

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

section Mean8
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma pf_zv_all (i : ℕ) : 0 ≤ zv n (inp J h η ε δ q) i ∧ zv n (inp J h η ε δ q) i ≤ 1 := by
  cases q with
  | partition =>
    rw [(pf_yz0 n _ (pf_ind_partition J h η ε δ).2 i).2]; exact ⟨le_rfl, zero_le_one⟩
  | xSubset S =>
    rw [(pf_yz0 n _ (pf_ind_xs J h η ε δ S).2 i).2]; exact ⟨le_rfl, zero_le_one⟩
  | pauli P => exact (pf_pauli_yz J h η ε δ P i).2

lemma pf_f_bound (s : Fin n → Spins (Mv n (inp J h η ε δ q))) :
    |Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ q))) * msgS n (inp J h η ε δ q) s| ≤
      Real.exp 1 := by
  have hW := pf_W_le J h η ε δ q s
  have hL := pf_Lr J h η ε δ q
  have hm := pf_msg_abs n (inp J h η ε δ q) (pf_zv_all J h η ε δ q) s
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : cycleInteraction J s * (1 / Lr n (inp J h η ε δ q)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; exact (le_abs_self _).trans hW
  have h2 := Real.exp_le_exp.2 h1
  calc Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ q))) * |msgS n (inp J h η ε δ q) s|
      ≤ Real.exp 1 * 1 := mul_le_mul h2 hm (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp 1 := mul_one _

lemma pf_tilt_prob (cfa : ℕ → ℝ) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    IsProbabilityMeasure (systemTilt (Kc n (inp J h η ε δ q) cfa) (wc n (inp J h η ε δ q)) J lam) :=
  P16.tilt_prob (baseL n (inp J h η ε δ q) cfa) _ (measurable_of_countable _) _
    (fun s => pf_V_le J h η ε δ q lam hl0 hl1 s)

lemma pf_A_eq :
    Xc (inp J h η ε δ q) J (flv n (inp J h η ε δ q)) =
      Zc (inp J h η ε δ q) J (flv n (inp J h η ε δ q)) (lamv n (inp J h η ε δ q)) *
        ∫ s, Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ q))) * msgS n (inp J h η ε δ q) s
          ∂ systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (wc n (inp J h η ε δ q)) J
            (lamv n (inp J h η ε δ q)) := by
  have hl0 := pf_lam0 J h η ε δ q
  have hl1 := (pf_lam1 J h η ε δ q).le
  have hL := pf_Lr J h η ε δ q
  have hti := P16.tilt_integral (baseL n (inp J h η ε δ q) (flv n (inp J h η ε δ q)))
    (fun s => lamv n (inp J h η ε δ q) * cycleInteraction J s) (measurable_of_countable _) _
    (fun s => pf_V_le J h η ε δ q _ hl0 hl1 s) _ (measurable_of_countable _) _ (pf_f_bound J h η ε δ q)
  have hZ : 0 < Zc (inp J h η ε δ q) J (flv n (inp J h η ε δ q)) (lamv n (inp J h η ε δ q)) :=
    P16.exp_int_pos _ _ (measurable_of_countable _) _ (fun s => pf_V_le J h η ε δ q _ hl0 hl1 s)
  have hst : systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (wc n (inp J h η ε δ q)) J
      (lamv n (inp J h η ε δ q)) = tilt (baseL n (inp J h η ε δ q) (flv n (inp J h η ε δ q)))
        (fun s => lamv n (inp J h η ε δ q) * cycleInteraction J s) := rfl
  rw [hst, hti]
  change _ = Zc (inp J h η ε δ q) J (flv n (inp J h η ε δ q)) (lamv n (inp J h η ε δ q)) *
    (_ / Zc (inp J h η ε δ q) J (flv n (inp J h η ε δ q)) (lamv n (inp J h η ε δ q)))
  rw [mul_div_cancel₀ _ hZ.ne']
  unfold Xc
  apply integral_congr_ae
  filter_upwards with s
  have hlam : 1 / Lr n (inp J h η ε δ q) + lamv n (inp J h η ε δ q) = 1 := by unfold lamv; ring
  have he : Real.exp (cycleInteraction J s) = Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ q))) *
      Real.exp (lamv n (inp J h η ε δ q) * cycleInteraction J s) := by
    rw [← Real.exp_add]; congr 1
    rw [show cycleInteraction J s * (1 / Lr n (inp J h η ε δ q)) + lamv n (inp J h η ε δ q) * cycleInteraction J s =
      cycleInteraction J s * (1 / Lr n (inp J h η ε δ q) + lamv n (inp J h η ε δ q)) by ring, hlam, mul_one]
  rw [he]; ring

lemma pf_hoeff_exp (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    2 * Real.exp (-((NAv n (inp J h η ε δ q) : ℝ) * (ε / 20) ^ 2) / (2 * Real.exp 1 ^ 2)) ≤ δ / 3 := by
  obtain ⟨hNA, _⟩ := pf_NA J h η ε δ q hε hδ hδ1
  have h6 : 1 < 6 / δ := by rw [lt_div_iff₀ hδ]; linarith
  have hLg : 0 < Real.log (6 / δ) := Real.log_pos h6
  have he1 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have he2 : Real.exp 1 ^ 2 < 8 := by nlinarith
  have hεε : 0 < ε * ε := by positivity
  have hN1 : Real.log (6 / δ) * 6400 ≤ (NAv n (inp J h η ε δ q) : ℝ) * (ε * ε) := by
    rwa [div_le_iff₀ hεε] at hNA
  have hX : Real.log (6 / δ) ≤ (NAv n (inp J h η ε δ q) : ℝ) * (ε / 20) ^ 2 / (2 * Real.exp 1 ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : Real.exp (-((NAv n (inp J h η ε δ q) : ℝ) * (ε / 20) ^ 2) / (2 * Real.exp 1 ^ 2)) ≤
      Real.exp (-Real.log (6 / δ)) := by
    rw [neg_div]; exact Real.exp_le_exp.2 (neg_le_neg hX)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
  have : (6 / δ)⁻¹ = δ / 6 := by rw [inv_div]
  rw [this] at h1
  linarith

lemma pf_mean_event (hn : 0 < n) (hJ : J.IsSymm) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (htv0 : ∀ cfa : ℕ → ℝ, (∀ i < n, cfa i = 0 ∨ cfa i = 1) → ∀ sc : ℝ, 0 ≤ sc →
      sc ≤ lamv n (inp J h η ε δ q) →
      tv (systemRun (Kc n (inp J h η ε δ q) cfa) (wc n (inp J h η ε δ q)) J sc
          (baseL n (inp J h η ε δ q) cfa) (TTv n (inp J h η ε δ q)))
        (systemTilt (Kc n (inp J h η ε δ q) cfa) (wc n (inp J h η ε δ q)) J sc) ≤ epsp n (inp J h η ε δ q))
    (hfl : ∀ i < n, flv n (inp J h η ε δ q) i = 0 ∨ flv n (inp J h η ε δ q) i = 1)
    (τ : ℕ → ℕ) (Nt : ℕ) (hN : NEL n (inp J h η ε δ q) + NAv n (inp J h η ε δ q) ≤ Nt) :
    1 - δ / 3 ≤ (Measure.pi (fun c : Fin Nt => tapeLaw.map (chSpins n (inp J h η ε δ q)
        (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c)))).real
      {v | |SAv n (inp J h η ε δ q)
              (fun a => if hc : NEL n (inp J h η ε δ q) + a < Nt then
                cycleInteraction J (v ⟨NEL n (inp J h η ε δ q) + a, hc⟩) else 0)
              (fun a => if hc : NEL n (inp J h η ε δ q) + a < Nt then
                msgS n (inp J h η ε δ q) (v ⟨NEL n (inp J h η ε δ q) + a, hc⟩) else 0) /
            (NAv n (inp J h η ε δ q) : ℝ) -
          ∫ s, Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ q))) * msgS n (inp J h η ε δ q) s
            ∂ systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (wc n (inp J h η ε δ q)) J
              (lamv n (inp J h η ε δ q))| ≤ ε / 18} := by
  classical
  have hNA := pf_NA J h η ε δ q hε hδ hδ1
  let μ : Fin Nt → Measure (Fin n → Spins (Mv n (inp J h η ε δ q))) := fun c => tapeLaw.map (chSpins n (inp J h η ε δ q)
        (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c))
  have hμ : ∀ c, IsProbabilityMeasure (μ c) := fun c =>
    Measure.isProbabilityMeasure_map (chSpins_meas n (inp J h η ε δ q) _ _ _).aemeasurable
  let Tm : Fin (NAv n (inp J h η ε δ q)) → Fin Nt := fun a => ⟨NEL n (inp J h η ε δ q) + a, by omega⟩
  have hTm : Function.Injective Tm := by
    intro a b hab
    have := congrArg Fin.val hab
    exact Fin.ext (by simpa [Tm] using this)
  let Pv := tapeLaw.map (chSpins n (inp J h η ε δ q) (flv n (inp J h η ε δ q)) (lamv n (inp J h η ε δ q)) 0)
  have hPvp : IsProbabilityMeasure Pv :=
    Measure.isProbabilityMeasure_map (chSpins_meas n (inp J h η ε δ q) _ _ _).aemeasurable
  have hPv_eq : Pv = systemRun (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (wc n (inp J h η ε δ q)) J
      (lamv n (inp J h η ε δ q)) (baseL n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (TTv n (inp J h η ε δ q)) :=
    (chain_law n hn J hJ h η ε δ q _ hfl _ 0).2
  have hPv : ∀ a, μ (Tm a) = Pv := by
    intro a
    show tapeLaw.map (chSpins n (inp J h η ε δ q) (cfC n (inp J h η ε δ q) (NEL n (inp J h η ε δ q) + a))
      (scC n (inp J h η ε δ q) (NEL n (inp J h η ε δ q) + a)) (τ (NEL n (inp J h η ε δ q) + a))) = _
    rw [(pf_cfC_mn n (inp J h η ε δ q) a).1, (pf_cfC_mn n (inp J h η ε δ q) a).2, hPv_eq,
      (chain_law n hn J hJ h η ε δ q _ hfl _ _).2]
    rfl
  have hlaw : (Measure.pi μ).map (fun v a => v (Tm a)) = Measure.pi (fun _ : Fin (NAv n (inp J h η ε δ q)) => Pv) := by
    rw [pi_marg μ Tm hTm]; congr 1; funext a; exact hPv a
  let f : (Fin n → Spins (Mv n (inp J h η ε δ q))) → ℝ := fun s =>
    Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ q))) * msgS n (inp J h η ε δ q) s
  have hH := mean_hoeff Pv f (measurable_of_countable f) (Real.exp 1) (Real.exp_pos 1) (pf_f_bound J h η ε δ q)
    (NAv n (inp J h η ε δ q)) hNA.2 (ε / 20) (by positivity)
  have hexp := pf_hoeff_exp J h η ε δ q hε hδ hδ1
  
  have hl0 := pf_lam0 J h η ε δ q
  have hl1 := (pf_lam1 J h η ε δ q).le
  have htp := pf_tilt_prob J h η ε δ q (flv n (inp J h η ε δ q)) _ hl0 hl1
  have hbias : |∫ s, f s ∂Pv - ∫ s, f s ∂ systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q)))
      (wc n (inp J h η ε δ q)) J (lamv n (inp J h η ε δ q))| ≤ ε / 180 := by
    have h1 := int_tv Pv (systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q)))
      (wc n (inp J h η ε δ q)) J (lamv n (inp J h η ε δ q))) f (Real.exp 1) (Real.exp_pos 1).le
      (pf_f_bound J h η ε δ q)
    have h2 := htv0 _ hfl _ hl0 le_rfl
    rw [← hPv_eq] at h2
    have h3 := pf_epsp_small J h η ε δ q hε
    have he1 := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h4 : 2 * Real.exp 1 * tv Pv (systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q)))
      (wc n (inp J h η ε δ q)) J (lamv n (inp J h η ε δ q))) ≤ 2 * Real.exp 1 * (ε / 1920) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    nlinarith
  
  have hsum : ∀ v : Fin Nt → Fin n → Spins (Mv n (inp J h η ε δ q)),
      SAv n (inp J h η ε δ q)
        (fun a => if hc : NEL n (inp J h η ε δ q) + a < Nt then
          cycleInteraction J (v ⟨NEL n (inp J h η ε δ q) + a, hc⟩) else 0)
        (fun a => if hc : NEL n (inp J h η ε δ q) + a < Nt then
          msgS n (inp J h η ε δ q) (v ⟨NEL n (inp J h η ε δ q) + a, hc⟩) else 0) =
      ∑ a, f (v (Tm a)) := by
    intro v
    unfold SAv
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro a _
    have ha : NEL n (inp J h η ε δ q) + (a : ℕ) < Nt := by omega
    simp only [dif_pos ha]
    rfl
  set G := {v : Fin Nt → Fin n → Spins (Mv n (inp J h η ε δ q)) | |SAv n (inp J h η ε δ q)
              (fun a => if hc : NEL n (inp J h η ε δ q) + a < Nt then
                cycleInteraction J (v ⟨NEL n (inp J h η ε δ q) + a, hc⟩) else 0)
              (fun a => if hc : NEL n (inp J h η ε δ q) + a < Nt then
                msgS n (inp J h η ε δ q) (v ⟨NEL n (inp J h η ε δ q) + a, hc⟩) else 0) /
            (NAv n (inp J h η ε δ q) : ℝ) -
          ∫ s, f s ∂ systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (wc n (inp J h η ε δ q)) J
              (lamv n (inp J h η ε δ q))| ≤ ε / 18} with hG
  have hsub : Gᶜ ⊆ (fun v a => v (Tm a)) ⁻¹'
      {ξ : Fin (NAv n (inp J h η ε δ q)) → Fin n → Spins (Mv n (inp J h η ε δ q)) |
        ε / 20 ≤ |(∑ a, f (ξ a)) / (NAv n (inp J h η ε δ q) : ℝ) - ∫ x, f x ∂Pv|} := by
    intro v hv
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, hsum] at hv ⊢
    by_contra hc
    push Not at hc hv
    have := abs_sub_le ((∑ a, f (v (Tm a))) / (NAv n (inp J h η ε δ q) : ℝ)) (∫ x, f x ∂Pv)
      (∫ s, f s ∂ systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (wc n (inp J h η ε δ q)) J
              (lamv n (inp J h η ε δ q)))
    linarith
  have hbad : (Measure.pi μ).real Gᶜ ≤ δ / 3 := by
    refine (measureReal_mono hsub).trans ?_
    rw [← real_map_preimage, hlaw]
    exact hH.trans hexp
  have hcomp := measureReal_add_measureReal_compl (μ := Measure.pi μ) (s := G) G.to_countable.measurableSet
  rw [probReal_univ] at hcomp
  linarith

end Mean8

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

lemma pf_exp_neg_le (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by linarith)
  linarith [Real.add_one_le_exp x]

lemma pf_quot_exp (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (x y : ℝ)
    (hx : 1 - ε / 100 ≤ x ∧ x ≤ 1 + ε / 100) (hy : 1 - ε / 100 ≤ y ∧ y ≤ 1 + ε / 100) :
    Real.exp (-(ε / 2)) ≤ x / y ∧ x / y ≤ Real.exp (ε / 2) := by
  have hy0 : 0 < y := by linarith
  constructor
  · refine (pf_exp_neg_le (ε / 2) (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) hy0]
    nlinarith
  · refine le_trans ?_ (by linarith [Real.add_one_le_exp (ε / 2)] : 1 + ε / 2 ≤ Real.exp (ε / 2))
    rw [div_le_iff₀ hy0]
    nlinarith

lemma pf_theta (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (x y : ℝ)
    (hx : 1 - ε / 100 ≤ x ∧ x ≤ 1 + ε / 100) (hy : 1 - ε / 100 ≤ y ∧ y ≤ 1 + ε / 100) :
    |x / y - 1| ≤ ε / 49 := by
  have hy0 : 0 < y := by linarith
  rw [show x / y - 1 = (x - y) / y by field_simp, abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
  rw [abs_le]
  constructor <;> nlinarith

lemma pf_norm_mk (re im : ℝ) (h : re ^ 2 + im ^ 2 = 1) (x : ℝ) : ‖(⟨re, im⟩ : ℂ) * (x : ℂ)‖ = |x| := by
  rw [Complex.norm_mul, Complex.norm_def, Complex.normSq_mk, Complex.norm_real, Real.norm_eq_abs]
  rw [show re * re + im * im = 1 by nlinarith, Real.sqrt_one, one_mul]

section Z9
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

lemma pf_Z_pos (cfa : ℕ → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < Zc (inp J h η ε δ q) J cfa c :=
  P16.exp_int_pos _ _ (measurable_of_countable _) _ (fun s => pf_V_le J h η ε δ q c hc0 hc1 s)

lemma pf_Z_lam_le (cfa : ℕ → ℝ) :
    Zc (inp J h η ε δ q) J cfa (lamv n (inp J h η ε δ q)) ≤ Real.exp 1 * Zc (inp J h η ε δ q) J cfa 1 := by
  unfold Zc
  rw [← integral_const_mul]
  apply integral_mono (Integrable.of_finite) (Integrable.of_finite)
  intro s
  have hW := pf_W_le J h η ε δ q s
  have hL := pf_Lr J h η ε δ q
  simp only [one_mul]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  unfold lamv
  have h1 : -(cycleInteraction J s) / Lr n (inp J h η ε δ q) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [neg_abs_le (cycleInteraction J s)]
  have : (1 - 1 / Lr n (inp J h η ε δ q)) * cycleInteraction J s =
      cycleInteraction J s + -(cycleInteraction J s) / Lr n (inp J h η ε δ q) := by ring
  rw [this]; linarith

end Z9

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

lemma pf_ratio (a Z E : ℝ) (hZ : 0 < Z) (h : (1 - a) * Z ≤ E ∧ E ≤ (1 + a) * Z) :
    1 - a ≤ E / Z ∧ E / Z ≤ 1 + a := by
  constructor
  · rw [le_div_iff₀ hZ]; exact h.1
  · rw [div_le_iff₀ hZ]; exact h.2

section Det
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ)

lemma pf_det (hn : 0 < n) (hJ : J.IsSymm) (hε : 0 < ε) (hε1 : ε < 1) (q : Query n) (E1 E2 SA : ℝ)
    (h1 : (1 - ε / 100) * Zc (inp J h η ε δ q) J (flv n (inp J h η ε δ q)) (c1v n (inp J h η ε δ q)) ≤ E1 ∧
      E1 ≤ (1 + ε / 100) * Zc (inp J h η ε δ q) J (flv n (inp J h η ε δ q)) (c1v n (inp J h η ε δ q)))
    (h2 : (1 - ε / 100) * Zc (inp J h η ε δ q) J (fun _ => 0) 1 ≤ E2 ∧
      E2 ≤ (1 + ε / 100) * Zc (inp J h η ε δ q) J (fun _ => 0) 1)
    (h3 : |SA / (NAv n (inp J h η ε δ q) : ℝ) -
          ∫ s, Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ q))) * msgS n (inp J h η ε δ q) s
            ∂ systemTilt (Kc n (inp J h η ε δ q) (flv n (inp J h η ε δ q))) (wc n (inp J h η ε δ q)) J
              (lamv n (inp J h η ε δ q))| ≤ ε / 18) :
    GoodOutput (ε / 2) q
      (⟨Gv n (inp J h η ε δ q) E1 E2 SA * (reim n (inp J h η ε δ q) n).1,
        Gv n (inp J h η ε δ q) E1 E2 SA * (reim n (inp J h η ε δ q) n).2⟩ : ℂ)
      (trotterTarget J h η (Mv n (inp J h η ε δ q)) q) := by
  have ht := target_formula n hn J hJ h η ε δ q
  dsimp only at ht
  obtain ⟨hden, hB, -, htgt⟩ := ht
  rw [htgt]
  have hl0 := pf_lam0 J h η ε δ q
  have hl1 := (pf_lam1 J h η ε δ q).le
  have hZ1 := pf_Z_pos J h η ε δ q (fun _ => 0) 1 zero_le_one le_rfl
  have hD0 : 0 < D0v n (inp J h η ε δ q) := by
    by_contra hc; push Not at hc; nlinarith
  have hr2 := pf_ratio _ _ _ hZ1 h2
  cases q with
  | partition =>
    obtain ⟨i0, i2⟩ := pf_ind_partition J h η ε δ
    have hre := pf_reim_one n _ (fun i => (pf_yz0 n _ i2 i).1) n
    show ExpApprox (ε / 2) _ _
    have hq := pf_quot_exp ε hε hε1 _ 1 hr2 ⟨by linarith, by linarith⟩
    rw [div_one] at hq
    refine ⟨_, hq.1, hq.2, ?_⟩
    rw [hre]
    unfold Gv
    rw [i0, i2]
    apply Complex.ext <;> simp <;> field_simp
  | xSubset S =>
    obtain ⟨i0, i2⟩ := pf_ind_xs J h η ε δ S
    have hre := pf_reim_one n _ (fun i => (pf_yz0 n _ i2 i).1) n
    have hc1 : c1v n (inp J h η ε δ (.xSubset S)) = 1 := by rw [pf_c1v, i2]; ring
    rw [hc1] at h1
    have hX : Xc (inp J h η ε δ (.xSubset S)) J (flv n (inp J h η ε δ (.xSubset S))) =
        Zc (inp J h η ε δ (.xSubset S)) J (flv n (inp J h η ε δ (.xSubset S))) 1 := by
      unfold Xc Zc
      apply integral_congr_ae; filter_upwards with s
      rw [pf_msg_one n _ (fun i => (pf_yz0 n _ i2 i).2) s, one_mul, mul_one]
    have hZ0 := pf_Z_pos J h η ε δ (.xSubset S) (flv n (inp J h η ε δ (.xSubset S))) 1 zero_le_one le_rfl
    have hr1 := pf_ratio _ _ _ hZ0 h1
    show ExpApprox (ε / 2) _ _
    have hq := pf_quot_exp ε hε hε1 _ _ hr1 hr2
    refine ⟨_, hq.1, hq.2, ?_⟩
    rw [hre, hX]
    unfold Gv
    rw [i0, i2]
    have hE2 : 0 < E2 := by nlinarith
    generalize Zc (inp J h η ε δ (.xSubset S)) J (flv n (inp J h η ε δ (.xSubset S))) 1 = Z0 at *
    generalize Zc (inp J h η ε δ (.xSubset S)) J (fun _ => 0) 1 = Z1 at *
    generalize sigv n (inp J h η ε δ (.xSubset S)) n * DFv n (inp J h η ε δ (.xSubset S)) = σ at *
    generalize D0v n (inp J h η ε δ (.xSubset S)) = D at *
    have hG : σ * E1 / (D * E2) * ((SA / (NAv n (inp J h η ε δ (.xSubset S)) : ℝ) - 1) * 0 + 1) * (1 - 0) +
        D * E2 * 0 = E1 / Z0 / (E2 / Z1) * (σ * Z0 / (D * Z1)) := by
      field_simp
      ring
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> rw [hG] <;> ring
  | pauli P =>
    obtain ⟨i0, i2⟩ := pf_ind_pauli J h η ε δ P
    have hnorm := pf_reim_norm n _ (fun i => (pf_pauli_yz J h η ε δ P i).1) n
    have hc1 : c1v n (inp J h η ε δ (.pauli P)) = lamv n (inp J h η ε δ (.pauli P)) := by rw [pf_c1v, i2]; ring
    rw [hc1] at h1
    have hX := pf_A_eq J h η ε δ (.pauli P)
    have hZ0 := pf_Z_pos J h η ε δ (.pauli P) (flv n (inp J h η ε δ (.pauli P))) _ hl0 hl1
    have hZle := pf_Z_lam_le J h η ε δ (.pauli P) (flv n (inp J h η ε δ (.pauli P)))
    have hr1 := pf_ratio _ _ _ hZ0 h1
    have hθ := pf_theta ε hε hε1 _ _ hr1 hr2
    have htp := pf_tilt_prob J h η ε δ (.pauli P) (flv n (inp J h η ε δ (.pauli P))) _ hl0 hl1
    have hA := P16.abs_int_le (systemTilt (Kc n (inp J h η ε δ (.pauli P))
        (flv n (inp J h η ε δ (.pauli P)))) (wc n (inp J h η ε δ (.pauli P))) J
          (lamv n (inp J h η ε δ (.pauli P))))
      (fun s => Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ (.pauli P)))) *
        msgS n (inp J h η ε δ (.pauli P)) s) (measurable_of_countable _) _ (pf_f_bound J h η ε δ (.pauli P))
    have hZF := pf_Z_pos J h η ε δ (.pauli P) (flv n (inp J h η ε δ (.pauli P))) 1 zero_le_one le_rfl
    show ‖_ - _‖ ≤ ε / 2
    rw [hX] at *
    unfold Gv
    rw [i0, i2]
    generalize (∫ s, Real.exp (cycleInteraction J s * (1 / Lr n (inp J h η ε δ (.pauli P)))) *
      msgS n (inp J h η ε δ (.pauli P)) s ∂ systemTilt (Kc n (inp J h η ε δ (.pauli P))
        (flv n (inp J h η ε δ (.pauli P)))) (wc n (inp J h η ε δ (.pauli P))) J
          (lamv n (inp J h η ε δ (.pauli P)))) = A at *
    generalize Zc (inp J h η ε δ (.pauli P)) J (flv n (inp J h η ε δ (.pauli P)))
      (lamv n (inp J h η ε δ (.pauli P))) = Z0 at *
    generalize Zc (inp J h η ε δ (.pauli P)) J (fun _ => 0) 1 = Z1 at *
    generalize Zc (inp J h η ε δ (.pauli P)) J (flv n (inp J h η ε δ (.pauli P))) 1 = ZF at *
    generalize sigv n (inp J h η ε δ (.pauli P)) n * DFv n (inp J h η ε δ (.pauli P)) = σ at *
    generalize D0v n (inp J h η ε δ (.pauli P)) = D at *
    generalize SA / (NAv n (inp J h η ε δ (.pauli P)) : ℝ) = Ah at *
    generalize reim n (inp J h η ε δ (.pauli P)) n = ri at *
    obtain ⟨re, im⟩ := ri
    simp only at hnorm ⊢
    have hE2 : 0 < E2 := by nlinarith
    have hkey : σ * E1 / (D * E2) * ((Ah - 1) * 1 + 1) * (1 - 0) + D * E2 * 0 - σ * (Z0 * A) / (D * Z1) =
        (σ * Z0 / (D * Z1)) * ((E1 / Z0) / (E2 / Z1) * Ah - A) := by
      field_simp
      ring
    have hout : (⟨(σ * E1 / (D * E2) * ((Ah - 1) * 1 + 1) * (1 - 0) + D * E2 * 0) * re,
        (σ * E1 / (D * E2) * ((Ah - 1) * 1 + 1) * (1 - 0) + D * E2 * 0) * im⟩ : ℂ) -
        (⟨re, im⟩ : ℂ) * ((σ * (Z0 * A) / (D * Z1) : ℝ) : ℂ) =
        (⟨re, im⟩ : ℂ) * ((σ * E1 / (D * E2) * ((Ah - 1) * 1 + 1) * (1 - 0) + D * E2 * 0 -
          σ * (Z0 * A) / (D * Z1) : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im] <;> ring
    rw [hout, pf_norm_mk re im hnorm, hkey, abs_mul]
    have hBabs : |σ * Z0 / (D * Z1)| ≤ Real.exp 1 := by
      rw [abs_div, abs_of_pos (mul_pos hD0 hZ1), div_le_iff₀ (mul_pos hD0 hZ1), abs_mul, abs_of_pos hZ0]
      rw [abs_mul, abs_of_pos hZF] at hB
      have e1 : |σ| * Z0 ≤ |σ| * (Real.exp 1 * ZF) := mul_le_mul_of_nonneg_left hZle (abs_nonneg _)
      have e2 : Real.exp 1 * (|σ| * ZF) ≤ Real.exp 1 * (D * Z1) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos 1).le
      nlinarith
    have hAh : |Ah| ≤ Real.exp 1 + 1 := by
      have := abs_sub_abs_le_abs_sub Ah A
      linarith
    have hT : |(E1 / Z0) / (E2 / Z1) * Ah - A| ≤ ε / 49 * (Real.exp 1 + 1) + ε / 18 := by
      rw [show (E1 / Z0) / (E2 / Z1) * Ah - A = ((E1 / Z0) / (E2 / Z1) - 1) * Ah + (Ah - A) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (mul_le_mul hθ hAh (abs_nonneg _) (by positivity)) h3
    have he1 := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have hx2 : Real.exp 1 * Real.exp 1 < 7.4 := by nlinarith
    calc |σ * Z0 / (D * Z1)| * |(E1 / Z0) / (E2 / Z1) * Ah - A|
        ≤ Real.exp 1 * (ε / 49 * (Real.exp 1 + 1) + ε / 18) :=
          mul_le_mul hBabs hT (abs_nonneg _) he0.le
      _ ≤ ε / 2 := by nlinarith [mul_lt_mul_of_pos_left hx2 hε, mul_lt_mul_of_pos_left he1 hε]

end Det

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.MI

section Congr
variable (n : ℕ) (inpf : ℕ → ℝ)

lemma pf_Yv_congr (Wc Wc' : ℕ → ℝ) (hW : ∀ c < NEL n inpf, Wc c = Wc' c) (e rho : ℕ) (he : e ≤ 1)
    (hrho : rho < RRv n inpf) : Yv n inpf Wc e rho = Yv n inpf Wc' e rho := by
  unfold Yv
  apply Finset.prod_congr rfl
  intro stg hs
  rw [Finset.mem_range] at hs
  congr 1
  apply Finset.sum_congr rfl
  intro js hj
  rw [Finset.mem_range] at hj
  rw [hW _ (pf_idx_lt n inpf e rho stg js he hrho hs hj)]

lemma pf_Ev_congr (Wc Wc' : ℕ → ℝ) (hW : ∀ c < NEL n inpf, Wc c = Wc' c) (e : ℕ) (he : e ≤ 1) :
    Ev n inpf Wc e = Ev n inpf Wc' e := by
  unfold Ev ansv cntv
  congr 3
  apply Finset.sum_congr rfl
  intro b _
  have hc : ∀ b', ((Finset.range (RRv n inpf)).filter (fun rho => bkv n inpf (Yv n inpf Wc e rho) = b')) =
      ((Finset.range (RRv n inpf)).filter (fun rho => bkv n inpf (Yv n inpf Wc' e rho) = b')) := by
    intro b'
    apply Finset.filter_congr
    intro rho hrho
    rw [Finset.mem_range] at hrho
    rw [pf_Yv_congr n inpf Wc Wc' hW e rho he hrho]
  simp only [hc]

lemma pf_OutG_congr (Nt : ℕ) (hN : NEL n inpf + NAv n inpf ≤ Nt) (Wc Wc' Sc Sc' : ℕ → ℝ)
    (hW : ∀ c < Nt, Wc c = Wc' c) (hS : ∀ c < Nt, Sc c = Sc' c) :
    OutG n inpf Wc Sc = OutG n inpf Wc' Sc' := by
  have hW' : ∀ c < NEL n inpf, Wc c = Wc' c := fun c hc => hW c (by omega)
  unfold OutG
  rw [pf_Ev_congr n inpf Wc Wc' hW' 0 (by omega), pf_Ev_congr n inpf Wc Wc' hW' 1 le_rfl]
  congr 1
  unfold SAv
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  simp only []
  rw [hW _ (by omega), hS _ (by omega)]

end Congr

lemma pf_inter3 {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (A B C : Set X)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (d : ℝ)
    (pA : 1 - d / 3 ≤ μ.real A) (pB : 1 - d / 3 ≤ μ.real B) (pC : 1 - d / 3 ≤ μ.real C) :
    1 - d ≤ μ.real (A ∩ B ∩ C) := by
  have hc : (A ∩ B ∩ C)ᶜ = (Aᶜ ∪ Bᶜ) ∪ Cᶜ := by
    rw [Set.compl_inter, Set.compl_inter]
  have h1 : μ.real (A ∩ B ∩ C)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ + μ.real Cᶜ := by
    rw [hc]
    refine (measureReal_union_le _ _).trans ?_
    linarith [measureReal_union_le (μ := μ) Aᶜ Bᶜ]
  rw [measureReal_compl (hA.inter hB |>.inter hC), measureReal_compl hA, measureReal_compl hB,
    measureReal_compl hC, probReal_univ] at h1
  linarith

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

theorem prob_final (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsSymm) (h η : Fin n → ℝ)
    (hspec : spectralWidth J * alpha (minField η) ≤ 1)
    (Hmix : ∀ (M : ℕ), 3 ≤ M →
      ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
      (∀ i, ValidCycle (K i) (w i)) →
      ∀ η0 : ℝ, 0 ≤ η0 → (∀ i, BoundedCycle η0 (K i)) →
      ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
        lam * spectralWidth J * alphaMesh M η0 < 1 →
        ∀ ε' : ℝ, 0 < ε' → ε' < 1 →
          ∀ t : ℕ, (t : ℝ) ≥ 2 * (1 / (1 - lam * spectralWidth J * alphaMesh M η0)) * n *
              Real.log ((annealingLength J : ℝ) / ε') →
            tv (systemRun K w J lam (systemBase K w) t) (systemTilt K w J lam) ≤ ε')
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (q : Query n)
    (τ : ℕ → ℕ) (hτ : ∀ c, τ c + Tch n (inp J h η ε δ q) + 1 ≤ τ (c + 1)) :
    let inpf := inp J h η ε δ q
    let out : Tape → ℂ := fun ω =>
      ⟨OutG n inpf (fun c => Wv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c)))
          (fun c => MSGv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c))) * (reim n inpf n).1,
        OutG n inpf (fun c => Wv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c)))
          (fun c => MSGv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c))) * (reim n inpf n).2⟩
    Measurable out ∧
      1 - δ ≤ tapeLaw.real {ω | GoodOutput (ε / 2) q (out ω) (trotterTarget J h η (Mv n inpf) q)} := by
  intro inpf out
  classical
  have htv0 : ∀ cfa : ℕ → ℝ, (∀ i < n, cfa i = 0 ∨ cfa i = 1) → ∀ sc : ℝ, 0 ≤ sc →
      sc ≤ lamv n (inp J h η ε δ q) →
      tv (systemRun (Kc n (inp J h η ε δ q) cfa) (wc n (inp J h η ε δ q)) J sc (baseL n (inp J h η ε δ q) cfa) (TTv n (inp J h η ε δ q)))
        (systemTilt (Kc n (inp J h η ε δ q) cfa) (wc n (inp J h η ε δ q)) J sc) ≤ epsp n (inp J h η ε δ q) :=
    fun cfa hcf sc h0 h1 => chain_tv n hn J hJ h η hspec Hmix ε δ hε hε1 hδ hδ1 q cfa hcf sc h0 h1
  have hfl : ∀ i < n, flv n (inp J h η ε δ q) i = 0 ∨ flv n (inp J h η ε δ q) i = 1 := by
    have ht := target_formula n hn J hJ h η ε δ q
    dsimp only at ht
    exact ht.2.2.1
  let Nt := NEL n (inp J h η ε δ q) + NAv n (inp J h η ε δ q)
  let vec : Tape → Fin Nt → Fin n → Spins (Mv n (inp J h η ε δ q)) := fun ω c =>
    chSpins n (inp J h η ε δ q) (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c) ω
  have hvec : Measurable vec := measurable_pi_lambda _ (fun c => chSpins_meas n (inp J h η ε δ q) _ _ _)
  let Wc : (Fin Nt → Fin n → Spins (Mv n (inp J h η ε δ q))) → ℕ → ℝ := fun v c =>
    if hc : c < Nt then cycleInteraction J (v ⟨c, hc⟩) else 0
  let Sc : (Fin Nt → Fin n → Spins (Mv n (inp J h η ε δ q))) → ℕ → ℝ := fun v c =>
    if hc : c < Nt then msgS n (inp J h η ε δ q) (v ⟨c, hc⟩) else 0
  let F : (Fin Nt → Fin n → Spins (Mv n (inp J h η ε δ q))) → ℂ := fun v =>
    ⟨OutG n (inp J h η ε δ q) (Wc v) (Sc v) * (reim n (inp J h η ε δ q) n).1, OutG n (inp J h η ε δ q) (Wc v) (Sc v) * (reim n (inp J h η ε δ q) n).2⟩
  have hO : ∀ ω, OutG n (inp J h η ε δ q) (fun c => Wv n (inp J h η ε δ q) (chFin n (inp J h η ε δ q) (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) ω (τ c)))
      (fun c => MSGv n (inp J h η ε δ q) (chFin n (inp J h η ε δ q) (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) ω (τ c))) =
      OutG n (inp J h η ε δ q) (Wc (vec ω)) (Sc (vec ω)) := by
    intro ω
    apply pf_OutG_congr n (inp J h η ε δ q) Nt le_rfl
    · intro c hc
      simp only [Wc, vec, dif_pos hc]
      exact pf_Wv_ch J h η ε δ q _ _ _ ω
    · intro c hc
      simp only [Sc, vec, dif_pos hc]
      exact pf_MSG_ch J h η ε δ q _ _ _ ω
  have hout : out = F ∘ vec := by
    funext ω
    simp only [out, inpf, Function.comp_apply, F]
    rw [hO ω]
  rw [hout]
  refine ⟨(measurable_of_countable F).comp hvec, ?_⟩
  have hμ : ∀ c : Fin Nt, IsProbabilityMeasure (tapeLaw.map (chSpins n (inp J h η ε δ q) (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c))) :=
    fun c => Measure.isProbabilityMeasure_map (chSpins_meas n (inp J h η ε δ q) _ _ _).aemeasurable
  have hjoint := chain_joint n (inp J h η ε δ q) τ hτ (cfC n (inp J h η ε δ q)) (scC n (inp J h η ε δ q)) Nt
  set G := {v : Fin Nt → Fin n → Spins (Mv n (inp J h η ε δ q)) | GoodOutput (ε / 2) q (F v) (trotterTarget J h η (Mv n (inp J h η ε δ q)) q)}
    with hG
  have hset : {ω | GoodOutput (ε / 2) q ((F ∘ vec) ω) (trotterTarget J h η (Mv n inpf) q)} = vec ⁻¹' G := rfl
  rw [hset, measureReal_def, ← Measure.map_apply hvec G.to_countable.measurableSet, ← measureReal_def]
  change 1 - δ ≤ (tapeLaw.map (fun ω (c : Fin Nt) => chSpins n (inp J h η ε δ q) (cfC n (inp J h η ε δ q) c) (scC n (inp J h η ε δ q) c) (τ c) ω)).real G
  rw [hjoint]
  have E0 := pf_est_event J h η ε δ q hn hJ hε hε1 hδ hδ1 htv0 hfl τ Nt (Nat.le_add_right _ _) 0 (by omega)
  have E1 := pf_est_event J h η ε δ q hn hJ hε hε1 hδ hδ1 htv0 hfl τ Nt (Nat.le_add_right _ _) 1 le_rfl
  have Em := pf_mean_event J h η ε δ q hn hJ hε hε1 hδ hδ1 htv0 hfl τ Nt le_rfl
  refine (pf_inter3 _ _ _ _ (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet δ E0 E1 Em).trans (measureReal_mono ?_)
  rintro v ⟨⟨h0, h1⟩, hm⟩
  simp only [Set.mem_ofPred_eq] at h0 h1 hm
  have hc0 : cfE n (inp J h η ε δ q) 0 = flv n (inp J h η ε δ q) := if_pos rfl
  have hce0 : ceV n (inp J h η ε δ q) 0 = c1v n (inp J h η ε δ q) := if_pos rfl
  have hc1 : cfE n (inp J h η ε δ q) 1 = fun _ => 0 := if_neg one_ne_zero
  have hce1 : ceV n (inp J h η ε δ q) 1 = 1 := if_neg one_ne_zero
  rw [hc0, hce0] at h0
  rw [hc1, hce1] at h1
  exact pf_det J h η ε δ hn hJ hε hε1 q (Ev n (inp J h η ε δ q) (Wc v) 0) (Ev n (inp J h η ε δ q) (Wc v) 1)
    (SAv n (inp J h η ε δ q) (fun a => Wc v (NEL n (inp J h η ε δ q) + a)) (fun a => Sc v (NEL n (inp J h η ε δ q) + a))) h0 h1 hm

end TFIMPhaseDiagram.Classical.M11

end
end


