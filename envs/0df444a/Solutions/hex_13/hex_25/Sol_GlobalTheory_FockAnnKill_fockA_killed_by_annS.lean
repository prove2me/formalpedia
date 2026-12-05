-- Prove2me | solution 1 for GlobalTheory.FockAnnKill.fockA_killed_by_annS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:05.995807+00:00
-- url     : https://prove2.me/submissions/60c359c3-faf9-4519-8e58-2379b137ca29

import Mathlib
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_1b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPolynomialSchwartzKilledByLongAnnihilation
import Theorems.hex_0d.hex_73.Thm_GlobalTheory_FockAnnKill_annS_mem
import Theorems.hex_01.hex_6c.Thm_GlobalTheory_FockAnnKill_exists_lowDeg
import Theorems.hex_e3.hex_b6.Thm_GlobalTheory_FockAnnKill_lowDeg_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockAnnKill
open MvPolynomial
variable {D : D7}
open scoped ComplexOrder
theorem solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (n : ℕ) (l : D.what₂.Tau → ℝ) (s : RealMat V), (∀ τ, IsCartanInv (gramAt D V τ) (s τ)) → ∀ φ ∈ fockA θ V n l s, ∃ N : ℕ, ∀ L : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin n) ℂ), L.length = N → L.foldr (fun q g => annS V l s θ q.1 q.2 g) φ = 0 := by
  intro D θ hθ V n l s hs φ hφ
  have hM : ∀ τ, (gramAt D V τ * s τ).IsHermitian := fun τ => (hs τ).2.2.isHermitian
  obtain ⟨N, hN⟩ := exists_lowDeg V l s hφ
  have key : ∀ (L : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin n) ℂ)) (M : ℕ), φ ∈ lowDeg θ V n l s (L.length + M) →
      L.foldr (fun q g => annS V l s θ q.1 q.2 g) φ ∈ lowDeg θ V n l s M := by
    intro L
    induction L with
    | nil => intro M h; simpa using h
    | cons q L ih =>
      intro M h
      rw [List.foldr_cons]
      refine annS_mem V l s hθ hM (ih (M + 1) ?_) q.1 q.2
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 M] using h
  refine ⟨N, fun L hL => ?_⟩
  have h := key L 0 (by rw [hL, Nat.add_zero]; exact hN)
  rw [lowDeg_zero] at h
  exact (Submodule.mem_bot ℂ).1 h
