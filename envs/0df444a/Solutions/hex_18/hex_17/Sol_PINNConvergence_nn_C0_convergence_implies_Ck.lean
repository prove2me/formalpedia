-- Prove2me | solution 1 for PINNConvergence.nn_C0_convergence_implies_Ck
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:03:59.249514+00:00
-- url     : https://prove2.me/submissions/619a7205-21ab-4c32-ac0d-450da2f5ae06

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PINNConvergence_Basic

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem _root_.solution {d : ℕ} (U : Set (Rd d)) (hU : IsBoundedDomain U)
    (σ : ℝ → ℝ) (k k' : ℕ) (hkk' : k < k') (hσ : ContDiff ℝ k' σ)
    (hσb : ∀ s ≤ k, (∃ M : ℝ, ∀ t, |iteratedDeriv s σ t| ≤ M) ∧
      ∃ K : NNReal, LipschitzWith K (iteratedDeriv s σ))
    (L : ℕ) (n : ℕ → ℕ) (hn : IsArch L n) (u : Rd d → ℝ) (hu : IsCkClosure k U u)
    (W : ℕ → ∀ l, Matrix (Fin (n l)) (Fin (inWidth d n l)) ℝ) (b : ℕ → ∀ l, Fin (n l) → ℝ)
    (hbdd : ∃ M : ℝ, ∀ j, ParamsBounded L (W j) (b j) M)
    (hconv : TendstoUniformlyOn (fun j => nnEval σ d L n (W j) (b j)) u atTop (closure U)) :
    TendstoCk k U (fun j => nnEval σ d L n (W j) (b j)) u := by
  classical
  have joint_jets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (F : P → Rd d → ℝ) (j m : ℕ)
      (hF : ContDiff ℝ (m+j : ℕ) (Function.uncurry F)) :
      ContDiff ℝ m (fun z : P × Rd d => iteratedFDeriv ℝ j (F z.1) z.2) := by
    induction j generalizing m with
    | zero =>
      simp only [Nat.add_zero] at hF
      exact (continuousMultilinearCurryFin0 ℝ (Rd d) ℝ).symm.contDiff.comp hF
    | succ j ih =>
      have hprev := ih (m+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hF)
      have hunc : ContDiff ℝ (m+1 : ℕ) (Function.uncurry
          (fun (z : P × Rd d) (x : Rd d) => iteratedFDeriv ℝ j (F z.1) x)) :=
        hprev.comp (contDiff_fst.fst.prodMk contDiff_snd)
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Rd d) ℝ).symm.contDiff.comp
        (hunc.fderiv (n := (m:WithTop ℕ∞)) contDiff_snd (by simp))
  let P := ((l : Fin L) → Fin (n l) → Fin (inWidth d n l) → ℝ) × ((l : Fin L) → Fin (n l) → ℝ)
  let p (a : ℕ) : P := ⟨fun l => W a l,fun l => b a l⟩
  let W' (q : P) (l : ℕ) : Matrix (Fin (n l)) (Fin (inWidth d n l)) ℝ :=
    if hl : l < L then q.1 ⟨l,hl⟩ else 0
  let b' (q : P) (l : ℕ) : Fin (n l) → ℝ := if hl : l < L then q.2 ⟨l,hl⟩ else 0
  let F (q : P) := nnEval σ d L n (W' q) (b' q)
  have last : L-1 < L := by have := hn.1; omega
  have same (a : ℕ) : F (p a) = nnEval σ d L n (W a) (b a) := by
    funext x
    have aux (l : ℕ) (hl : l < L) : layerOut σ d n (W' (p a)) (b' (p a)) (WithLp.ofLp x) l =
        layerOut σ d n (W a) (b a) (WithLp.ofLp x) l := by
      induction l with
      | zero => simp [layerOut,W',b',hl,p]
      | succ l ih => simp only [layerOut,ih (by omega)]
                     simp [W',b',hl,p]
    exact Finset.sum_congr rfl fun i _ => congrFun (aux _ last) i
  have smooth : ContDiff ℝ k' (Function.uncurry F) := by
    have wcoord (l : ℕ) (hl : l < L) (i : Fin (n l)) (a : Fin (inWidth d n l)) :
        ContDiff ℝ k' (fun z : P × Rd d => W' z.1 l i a) := by
      have eq (q : P) : W' q l = q.1 ⟨l,hl⟩ := dif_pos hl
      simp only [eq]
      dsimp only [P]
      exact (contDiff_apply_apply ℝ ℝ i a).comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun l : Fin L => Fin (n l) → Fin (inWidth d n l) → ℝ) ⟨l,hl⟩).contDiff).comp (contDiff_fst.comp contDiff_fst))
    have bcoord (l : ℕ) (hl : l < L) (i : Fin (n l)) :
        ContDiff ℝ k' (fun z : P × Rd d => b' z.1 l i) := by
      have eq (q : P) : b' q l = q.2 ⟨l,hl⟩ := dif_pos hl
      simp only [eq]
      dsimp only [P]
      exact (contDiff_apply ℝ ℝ i).comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun l : Fin L => Fin (n l) → ℝ) ⟨l,hl⟩).contDiff).comp (contDiff_snd.comp contDiff_fst))
    have aux (l : ℕ) (hl : l<L) (i : Fin (n l)) : ContDiff ℝ k' (fun z : P × Rd d =>
        layerOut σ d n (W' z.1) (b' z.1) (WithLp.ofLp z.2) l i) := by
      induction l with
      | zero =>
        simp only [layerOut,Pi.add_apply,Matrix.mulVec,dotProduct]
        exact (ContDiff.sum (s := Finset.univ) (fun a _ => (wcoord _ hl i a).mul ((@EuclideanSpace.proj (Fin d) ℝ _ a).contDiff.comp contDiff_snd))).add (bcoord _ hl i)
      | succ l ih =>
        simp only [layerOut,Pi.add_apply,Matrix.mulVec,dotProduct]
        apply ContDiff.add
        · apply ContDiff.sum
          intro a _
          apply ContDiff.mul
          · exact wcoord _ hl i a
          · exact hσ.comp (ih (by omega) a)
        · exact bcoord _ hl i
    exact ContDiff.sum (s := Finset.univ) fun i _ => aux _ last i
  obtain ⟨M,hM⟩ := hbdd
  have bounded (a : ℕ) : p a ∈ Metric.closedBall (0:P) (max M 0) := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    have pos := le_max_right M 0
    constructor
    · apply (pi_norm_le_iff_of_nonneg pos).2
      intro l
      apply (pi_norm_le_iff_of_nonneg pos).2
      intro i
      apply (pi_norm_le_iff_of_nonneg pos).2
      intro t
      exact ((hM a l l.isLt).1 i t).trans (le_max_left _ _)
    · apply (pi_norm_le_iff_of_nonneg pos).2
      intro l
      apply (pi_norm_le_iff_of_nonneg pos).2
      intro i
      exact ((hM a l l.isLt).2 i).trans (le_max_left _ _)
  intro j hj
  have sj : ContDiff ℝ (0+j : ℕ) (Function.uncurry F) := smooth.of_le (by exact_mod_cast (by omega : 0+j ≤ k'))
  have jet := (joint_jets F j 0 sj).continuous
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra! hbad
  obtain ⟨φ,hφ,hφbad⟩ := extraction_of_frequently_atTop hbad
  choose x hx he using hφbad
  have compact := (isCompact_closedBall (0:P) (max M 0)).prod hU.1.isCompact_closure
  obtain ⟨⟨q,y⟩,_,ψ,hψ,hlim⟩ := compact.tendsto_subseq (x := fun i => (p (φ i),x i))
    (fun i => ⟨bounded _,subset_closure (hx i)⟩)
  have hqu : Set.EqOn (F q) u U := by
    intro z hz
    have ht := smooth.continuous.continuousAt.tendsto.comp (hlim.fst_nhds.prodMk_nhds (tendsto_const_nhds (x := z)))
    apply tendsto_nhds_unique ht
    simpa only [Function.comp_def,Function.uncurry_apply_pair,same] using
      ((hconv.tendsto_at (subset_closure hz)).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  have h1 := jet.continuousAt.tendsto.comp hlim
  have h2 := jet.continuousAt.tendsto.comp ((tendsto_const_nhds (x := q)).prodMk_nhds hlim.snd_nhds)
  have h0 := h2.dist h1
  rw [dist_self] at h0
  obtain ⟨a,ha⟩ := (h0.eventually (gt_mem_nhds hε)).exists
  have ha' := he (ψ a)
  rw [← (hqu.iteratedFDerivWithin j (hx _)), ← same, iteratedFDerivWithin_of_isOpen j hU.2.1 (hx _),
    iteratedFDerivWithin_of_isOpen j hU.2.1 (hx _)] at ha'
  exact (not_lt_of_ge ha') ha

end PINNConvergence
