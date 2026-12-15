-- Prove2me | solution 1 for Noncomputability.Advances.separation_from_constructions
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:19:07.329809+00:00
-- url     : https://prove2.me/submissions/c8f998fc-310e-49ae-a791-80c886378101

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_3f.hex_ca.Def_NCCode06
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Decay.Weak -/
section
/-! # The two open sides of the entropy threshold are inseparable

Search for acceptance strictly above the proposed lower bound. The
program can behave arbitrarily at equality without affecting this search.
-/
namespace Noncomputability.Advances
open Filter Topology

theorem full_of_entropy (T : Channel) (R : ℝ) (h : T.hInf < R) :
    FullOverlap (rangeProj T) R := by
  intro ε he
  have hu : max 0 (1 - ε) < 1 := max_lt one_pos (by linarith)
  filter_upwards [(overlap_tendsto_one T R h).eventually_const_lt hu] with n hn
  by_contra! bad
  refine hn.not_ge ((overlap_le_iff T R n _ (le_max_left 0 (1 - ε))).mpr ?_)
  intro y hy hr
  exact (bad y hy hr).trans (le_max_right _ _)

theorem separation_from_constructions (tests : HardTests) (entropy : EntropyConstruction) :
    ¬ SeparatesOverlap := by
  rintro ⟨p,hp,test⟩
  apply no_nonnegative_lower tests entropy
  intro T x ht hx hn
  obtain ⟨z,S,hz,ok,hbase⟩ := effective_projections ht
  have he (i) : (S i).hInf ≤ (T i).hInf := by
    by_contra! h
    have eq : Lambda (S i) (T i).hInf = Lambda (T i) (T i).hInf :=
      (projection_formula _ _).symm.trans (hbase i _)
    have low := (decay_criterion (S i) _ (T i).hInf_nonneg).1.mp h
    rw [eq] at low
    exact (lt_irrefl _ ((decay_criterion _ _ (T i).hInf_nonneg).1.mpr low))
  have half : Named (fun a : Stage × ℕ => 1 / ((a.2:ℝ)+1)) := by
    refine ⟨fun a => (1,0,a.2), (Computable.const 1).pair
      ((Computable.const 0).pair Computable.snd),?_⟩
    intro a
    simp [Fraction.val_eq]
  obtain ⟨r,hr,eq⟩ := (hx.comp Computable.fst).add half
  have re : REPred fun a : Stage × ℕ => p (z a.1,r a) :=
    Partrec.comp hp ((hz.comp Computable.fst).pair hr)
  refine (dovetail_re re).of_eq fun i => ?_
  have step (n : ℕ) : x i < (r (i,n)).val := by
    rw [eq]
    exact lt_add_of_pos_right _ (by positivity)
  constructor
  · rintro ⟨n,hp⟩
    have h := (test _ _ (ok i) (r (i,n)) ((hn i).trans (step n).le)).2
    by_contra! bad
    exact h (full_of_entropy _ _ (((he i).trans bad).trans_lt (step n))) hp
  · intro h
    have hu : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add,Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
        (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    obtain ⟨n,hn'⟩ := (hu.eventually (gt_mem_nhds (sub_pos.mpr h))).exists
    have hr' := (hn i).trans (step n).le
    refine ⟨n, (test _ _ (ok i) _ hr').1 ?_⟩
    rw [hbase]
    refine (decay_criterion (T i) _ hr').1.mp ?_
    rw [eq]
    exact (lt_sub_iff_add_lt'.mp hn')

end Noncomputability.Advances
end

open Noncomputability Noncomputability.Advances

theorem solution : ∀ (tests : HardTests) (entropy : EntropyConstruction),
    ¬ SeparatesOverlap :=
  @Noncomputability.Advances.separation_from_constructions
