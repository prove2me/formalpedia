-- Prove2me | solution 1 for MayersUSQC.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:38:05.347278+00:00
-- url     : https://prove2.me/submissions/f03b9514-3837-4b57-9b79-ad1d576fc471

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol

open MayersUSQC
open scoped Kronecker Matrix

private lemma grouped_sum {I K M : Type} [Fintype I] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (g : I → K) (u v : I → M) (F : K → M →+ ℝ)
    (h : ∀ k, ∑ i ∈ Finset.univ.filter (fun i => g i = k), u i =
              ∑ i ∈ Finset.univ.filter (fun i => g i = k), v i) :
    ∑ i, F (g i) (u i) = ∑ i, F (g i) (v i) := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun i => F (g i) (u i)),
      ← Finset.sum_fiberwise Finset.univ g (fun i => F (g i) (v i))]
  apply Finset.sum_congr rfl
  intro k _
  have step (z : I → M) :
      ∑ i ∈ Finset.univ.filter (fun i => g i = k), F (g i) (z i) =
        F k (∑ i ∈ Finset.univ.filter (fun i => g i = k), z i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [step, step, h]

theorem solution (N : ℕ) (P : Params) (_hδ : 0 < P.δ) (_hpT : 0 < P.pT) (_hpT1 : P.pT ≤ 1)
    (_hε : 0 < P.ε) (_hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (_hB : IsBobDetector B)
    (hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) :
    origLaw P rule X1 B S true = origLaw P rule X1 B S false := by
  classical
  funext x
  unfold origLaw
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun g _ => ?_
  let report (h : Outcome N) := (detectedSet h, restrictOutcome R h)
  let ψ := S.V *ᵥ bb84 g a
  let f (p : PubPre N) (U : Matrix bS bS ℂ) : ℝ :=
    let gE : p.keySet → ZMod 2 := fun i => g i.1
    let s := rule.F p *ᵥ gE
    ∑ K : Matrix (Fin (rule.m0 p)) p.keySet (ZMod 2), ∑ j : J,
      let v : OrigView N rule J := (⟨p, s, K⟩, j)
      if (⟨v, finalKey P rule X1 v (K *ᵥ gE)⟩ : KeyView (OrigView N rule J)
          (finalLen P rule X1)) = x then
        tapePrior P.pT R * ((2 : ℝ) ^ (rule.m0 p * p.nE))⁻¹ *
          (star ψ ⬝ᵥ ((U ⊗ₖ S.meas ⟨p, s, K⟩ j) *ᵥ ψ)).re
      else 0
  have hadd (p : PubPre N) (U W : Matrix bS bS ℂ) : f p (U + W) = f p U + f p W := by
    unfold f
    simp only [Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
      mul_add, ← Finset.sum_add_distrib, ite_add_ite, add_zero]
  let F (z : Finset (Fin N) × Outcome N) : Matrix bS bS ℂ →+ ℝ :=
    let p : PubPre N := ⟨a, b, R, maskOn R g, z.1, z.2⟩
    AddMonoidHom.mk' (f p) (hadd p)
  apply grouped_sum report (B (flipOutside b R)) (B b) F
  rintro ⟨D, hR⟩
  simpa only [report, Prod.mk.injEq] using (hdet b R D hR).symm
