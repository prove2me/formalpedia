-- Prove2me | Definitions.hex_e9.hex_ca.Def_DynThreshRD_LatentModel
-- name    : DynThreshRD_LatentModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:37.804815+00:00
-- url     : https://prove2.me/theorems/e9cae9cc-e243-50d1-97ca-195f77f44cc0
-- title:
--   The latent-state (partially observed Markov decision process) model (4)
-- statement:
--   A state U_t in an arbitrary measurable space, with an initial law P[U_0], kernels P[Z_t | U_t] on ℝ ∪ {-∞} and P[Y_t, U_{t+1} | U_t, S_t, Z_t, A_t], none depending on the cutoff; under π_c the latent trajectory law draws Z_t, sets A_t = 1{Z_t ≥ c} and draws (Y_t, U_{t+1}); its observed part is (Z_t, A_t, Y_t)_t.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Section 1.2, p. 4, eq. (4)

import Definitions.hex_a1.hex_86.Def_DynThreshRD_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # The latent-state (partially observed MDP) model (4), arXiv:2512.15244v2, p. 4

A (possibly unobserved) state `U_t` in an arbitrary measurable space `U`, with kernels
`P[U_0]`, `P[Z_t | U_t]` and `P[Y_t, U_{t+1} | U_t, S_t, Z_t, A_t]`, none depending on the
cutoff.  The last kernel may depend on `U_t` (the proof of Proposition 2, pp. 27-28, conditions
on `U_t`; a kernel not depending on `U_t`, as printed in (4), is a special case). -/

/-- The latent-state model (4). -/
structure LatentModel (U : Type*) [MeasurableSpace U] where
  /-- `P[U_0]`. -/
  u0 : Measure U
  u0_prob : IsProbabilityMeasure u0
  /-- `P[Z_t | U_t]` on `ℝ ∪ {-∞}`. -/
  kZ : (t : ℕ) → Kernel U EReal
  /-- `P[Y_t, U_{t+1} | U_t, S_t, Z_t, A_t]`. -/
  kYU : (t : ℕ) → Kernel (U × PHist t × EReal × Bool) (ℝ × U)
  markovZ : ∀ t, IsMarkovKernel (kZ t)
  markovYU : ∀ t, IsMarkovKernel (kYU t)
  /-- The running variable takes values in `ℝ ∪ {-∞}`. -/
  noTop : ∀ t u, kZ t u {⊤} = 0

attribute [instance] LatentModel.markovZ LatentModel.markovYU

variable {U : Type*} [MeasurableSpace U]

/-! Latent trajectories are elements of `ℕ → U × Obs`: coordinate `0` is `(U_0, default)`,
and coordinate `t + 1` is `(U_{t+1}, (Z_t, A_t, Y_t))`. -/

/-- `U_t` from a latent trajectory prefix up to coordinate `t`. -/
def uCur (t : ℕ) (x : (i : Iic t) → U × Obs) : U := (x ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1

lemma measurable_uCur (t : ℕ) : Measurable (uCur (U := U) t) :=
  measurable_fst.comp (measurable_pi_apply _)

/-- The observed history `S_t` from a latent trajectory prefix. -/
def sCur (t : ℕ) (x : (i : Iic t) → U × Obs) : PHist t :=
  fun j => (x ⟨j.1 + 1, by have := j.2; simp only [Finset.mem_Iic]; omega⟩).2

lemma measurable_sCur (t : ℕ) : Measurable (sCur (U := U) t) :=
  measurable_pi_lambda _ (fun _ => measurable_snd.comp (measurable_pi_apply _))

/-- One step of (4) under `π_c`: `Z_t ~ P[Z_t | U_t]`, `A_t = 1{Z_t ≥ c}`,
`(Y_t, U_{t+1}) ~ P[Y_t, U_{t+1} | U_t, S_t, Z_t, A_t]`. -/
def latentStep (L : LatentModel U) (c : ℝ) (t : ℕ) :
    Kernel ((i : Iic t) → U × Obs) (U × Obs) :=
  (((L.kZ t).comap (uCur t) (measurable_uCur t)) ⊗ₖ
    ((L.kYU t).comap (fun p : ((i : Iic t) → U × Obs) × EReal =>
        (uCur t p.1, sCur t p.1, p.2, thr c p.2))
      ((measurable_uCur t).comp measurable_fst |>.prodMk
        (((measurable_sCur t).comp measurable_fst).prodMk
          (measurable_snd.prodMk ((measurable_thr c).comp measurable_snd)))))).map
    (fun p : EReal × (ℝ × U) => (p.2.2, ((p.1, thr c p.1, p.2.1) : Obs)))

lemma measurable_latentOut (c : ℝ) :
    Measurable (fun p : EReal × (ℝ × U) => (p.2.2, ((p.1, thr c p.1, p.2.1) : Obs))) :=
  (measurable_snd.comp measurable_snd).prodMk
    (measurable_fst.prodMk (((measurable_thr c).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)))

instance (L : LatentModel U) (c : ℝ) (t : ℕ) : IsMarkovKernel (latentStep L c t) := by
  unfold latentStep
  exact Kernel.IsMarkovKernel.map _ (measurable_latentOut c)

/-- The law of the latent trajectory `(U_0, Z_0, A_0, Y_0, U_1, …)` under `π_c`. -/
def latentLaw (L : LatentModel U) (c : ℝ) : Measure (ℕ → U × Obs) :=
  Kernel.trajMeasure (X := fun _ => U × Obs) (L.u0.map (fun u => (u, (default : Obs))))
    (latentStep L c)

/-- The observed part `(Z_t, A_t, Y_t)_t` of a latent trajectory. -/
def obsPart (ω : ℕ → U × Obs) : ℕ → Obs := fun n => (ω n).2

end DynThreshRD

end


