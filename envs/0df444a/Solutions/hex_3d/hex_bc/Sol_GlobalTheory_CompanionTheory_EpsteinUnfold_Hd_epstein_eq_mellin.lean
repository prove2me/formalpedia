-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.epstein_eq_mellin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:36.973829+00:00
-- url     : https://prove2.me/submissions/df2762b7-ac92-4888-9a94-c6425b1170fe

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_cd.hex_7e.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_lineZeta_mulVec
import Theorems.hex_4c.hex_e1.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_lines_eq_mellin
import Theorems.hex_00.hex_0b.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_mellin_eq_zero_of_isEmpty
import Theorems.hex_36.hex_b0.Thm_GlobalTheory_T_linearChange_mem_schwartzBruhatPi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
theorem solution {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]
    [DecidableEq ι] (w : InfinitePlace k) (ω : HeckeCharacter k) {Ψ : (ι → 𝔸[k]) → ℂ}
    (hΨ : Ψ ∈ schwartzBruhatPi k ι) {z : ℂ} (hz : (Fintype.card ι : ℝ) < z.re)
    (m : GL ι 𝔸[k]) :
    Summable (fun l : Projectivization k (ι → k) ↦
        ‖lineZeta Ψ ω z (((m⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ ratV l.rep)‖) ∧
      epstein Ψ ω z m =
        mellin (fun x ↦ thetaCFun w (ltr m⁻¹ Ψ) ω x - thetaCConst (ltr m⁻¹ Ψ) ω)
          (z + (archExponent w ω : ℂ) * Complex.I) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · haveI : IsEmpty (Projectivization k (ι → k)) :=
      ⟨fun l ↦ l.rep_nonzero (Subsingleton.elim _ _)⟩
    rw [mellin_eq_zero_of_isEmpty, epstein, tsum_empty]
    exact ⟨Summable.of_finite, rfl⟩
  · have hz1 : 1 < z.re := by
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      linarith
    have h := lines_eq_mellin w ω (GlobalTheory.T.linearChange_mem_schwartzBruhatPi hΨ m⁻¹) hz hz1
    simp only [epstein, lineZeta_mulVec]
    exact h
