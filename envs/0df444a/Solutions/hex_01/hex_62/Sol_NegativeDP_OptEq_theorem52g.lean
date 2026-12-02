-- Prove2me | solution 1 for NegativeDP.OptEq.theorem52g
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:23:31.318248+00:00
-- url     : https://prove2.me/submissions/84ad2d0b-1ef7-4e90-ad92-2227e46edd9e

import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_40.hex_76.Def_NegativeDP_OptEq_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan IsGenerated IsGeneratedPlan)

lemma r9ndp_measurable_T {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : NegativeDP.Stationary.Problem S A) (f : {g : S → A // Measurable g})
    (u : S → EReal) (hu : NegativeDP.Stationary.IsNegM u) :
    Measurable (NegativeDP.Stationary.T P f u) := by
  haveI := P.q_markov
  have hpair : Measurable (fun s => (s, f.1 s)) := measurable_id.prodMk f.2
  let K : Kernel S S := P.q.comap (fun s => (s, f.1 s)) hpair
  haveI : IsMarkovKernel K := by dsimp [K]; infer_instance
  have hX : Measurable (fun x : S × S => ENNReal.ofReal (-P.r (x.1, f.1 x.1, x.2)) +
      (-u x.2).toENNReal) := by
    have hR : Measurable (fun x : S × S => ENNReal.ofReal (-P.r (x.1, f.1 x.1, x.2))) :=
      ENNReal.measurable_ofReal.comp (P.r_measurable.comp (measurable_fst.prodMk ((f.2.comp measurable_fst).prodMk measurable_snd))).neg
    have hV : Measurable (fun x : S × S => (-u x.2).toENNReal) :=
      EReal.continuous_toENNReal.measurable.comp (hu.1.comp measurable_snd).neg
    exact hR.add hV
  have hL : Measurable (fun s => ∫⁻ t, ENNReal.ofReal (-P.r (s, f.1 s, t)) +
      (-u t).toENNReal ∂P.q (s, f.1 s)) := hX.lintegral_kernel_prod_right' (κ := K)
  exact (continuous_coe_ennreal_ereal.measurable.comp hL).neg

open NegativeDP.OptEq

theorem solution {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] (P : NegativeDP.Stationary.Problem S A) (π : MarkovPlan S A) (u : S → EReal) (hu : NegativeDP.Stationary.IsNegM u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : {g : S → A // Measurable g}, IsGenerated π f ∧
      ∀ s, U P π u s - (ε : EReal) ≤ NegativeDP.Stationary.T P f u s := by
  classical
  have hT : ∀ n, Measurable (NegativeDP.Stationary.T P (π n) u) :=
    fun n => r9ndp_measurable_T P (π n) u hu
  have hU : Measurable (U P π u) := Measurable.iSup hT
  have hnonpos : ∀ s, U P π u s ≤ 0 := by
    intro s
    apply iSup_le
    intro n
    exact EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)
  have hex : ∀ s, ∃ n, U P π u s - (ε : EReal) ≤ NegativeDP.Stationary.T P (π n) u s := by
    intro s
    by_cases hb : U P π u s = ⊥
    · exact ⟨0, by rw [hb, EReal.bot_sub]; exact bot_le⟩
    · have ht : U P π u s ≠ ⊤ := (lt_of_le_of_lt (hnonpos s) (by simp)).ne
      have hlt : U P π u s - (ε : EReal) < U P π u s := by
        calc
          U P π u s - (ε : EReal) = (((U P π u s).toReal - ε : ℝ) : EReal) := by
            rw [EReal.coe_sub, EReal.coe_toReal ht hb]
          _ < ((U P π u s).toReal : EReal) := EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
          _ = U P π u s := EReal.coe_toReal ht hb
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
      exact ⟨n, hn.le⟩
  have hp : ∀ n, MeasurableSet {s | U P π u s - (ε : EReal) ≤ NegativeDP.Stationary.T P (π n) u s} :=
    fun n => measurableSet_le (hU.sub measurable_const) (hT n)
  let idx : S → ℕ := fun s => Nat.find (hex s)
  have hidx : Measurable idx := measurable_find hex hp
  let f : {g : S → A // Measurable g} :=
    ⟨fun s => (π (idx s)).1 s, Measurable.find (fun n => (π n).2) hp hex⟩
  refine ⟨f, ?_, ?_⟩
  · refine ⟨fun n => {s | idx s = n}, ?_, ?_, ?_, ?_⟩
    · intro n
      exact hidx (measurableSet_singleton n)
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro s hsi hsj
      exact hij (hsi.symm.trans hsj)
    · ext s
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨idx s, rfl⟩
    · intro n s hs
      change (π (idx s)).1 s = (π n).1 s
      rw [hs]
  · intro s
    have heq : NegativeDP.Stationary.T P f u s = NegativeDP.Stationary.T P (π (idx s)) u s := rfl
    rw [heq]
    exact Nat.find_spec (hex s)
