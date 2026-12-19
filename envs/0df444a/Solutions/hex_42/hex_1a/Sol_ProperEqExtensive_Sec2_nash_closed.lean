-- Prove2me | solution 1 for ProperEqExtensive.Sec2.nash_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:32:52.179464+00:00
-- url     : https://prove2.me/submissions/79d76a86-b220-4749-84e7-5af54f0d0020

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

theorem expUtil_continuous (G : NFGame ι S) (i : ι) : Continuous (fun π : ∀ j, S j → ℝ => G.expUtil i π) := by
  unfold NFGame.expUtil
  fun_prop

theorem devUtil_continuous (G : NFGame ι S) (i : ι) (a : S i) :
    Continuous (fun π : ∀ j, S j → ℝ => G.devUtil i a π) := by
  unfold NFGame.devUtil
  classical
  exact (expUtil_continuous G i).comp (continuous_id.update i continuous_const)

theorem nash_closed' (G : NFGame ι S) (πk : ℕ → ∀ j, S j → ℝ) (πs : ∀ j, S j → ℝ)
    (hk : ∀ k, G.IsNash (πk k)) (hlim : Tendsto πk atTop (𝓝 πs)) : G.IsNash πs := by
  refine ⟨fun i => ⟨fun s => ?_, ?_⟩, fun i a => ?_⟩
  · have hc : Tendsto (fun t => πk t i s) atTop (𝓝 (πs i s)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) s
    exact ge_of_tendsto hc (Eventually.of_forall fun t => (hk t).1 i |>.1 s)
  · have h1 : Tendsto (fun t => ∑ s, πk t i s) atTop (𝓝 (∑ s, πs i s)) :=
      tendsto_finsetSum _ fun s _ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) s
    have h2 : (fun t => ∑ s, πk t i s) = fun _ => (1 : ℝ) := funext fun t => ((hk t).1 i).2
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · exact le_of_tendsto_of_tendsto (((devUtil_continuous G i a).tendsto πs).comp hlim)
      (((expUtil_continuous G i).tendsto πs).comp hlim)
      (Eventually.of_forall fun t => (hk t).2 i a)

end ProperEqExtensive.Sec2

open ProperEqExtensive Filter Topology in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πk : ℕ → ∀ j, S j → ℝ) (πs : ∀ j, S j → ℝ)
    (hk : ∀ k, G.IsNash (πk k)) (hlim : Tendsto πk atTop (𝓝 πs)) : G.IsNash πs :=
  ProperEqExtensive.Sec2.nash_closed' G πk πs hk hlim
