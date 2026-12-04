-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.jf_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:09:59.989552+00:00
-- url     : https://prove2.me/submissions/629c8b07-6fea-4c70-8a4e-27defcc296c8

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum
import Theorems.hex_ca.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_Phi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory Formalism.FourierDecayAlt.P.MAx1.An
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3
theorem _root_.solution {N : ℕ} {X : (ℝ → ℝ) → Qp P.r P.TT → Iota P N → ℂ} (h : MAx2.Jet.JF P N X) :
    ∃ (m : ℕ) (cc : ℕ → Qp P.r P.TT → Iota P N → ℂ), ∀ φ : ℝ → ℝ, LE.SmoothLog φ → ∀ ω a,
      X φ ω a = ∑ q ∈ Finset.range (m + 1), ((LE.ld q φ (Gq P ω) : ℝ) : ℂ) * cc q ω a := by
  have hJ : ∀ a : Iota P N, ∃ (n : ℕ) (qs : Fin n → ℕ) (cc : Fin n → SmQ P.r P.TT), ∀ φ, LE.SmoothLog φ →
      ∀ x, X φ x a = ∑ t, ((LE.ld (qs t) φ (Gq P x) : ℝ) : ℂ) * evQ P (cc t) x := by
    intro a
    obtain ⟨F, ⟨n, qs, cc, hF⟩, hh⟩ := h a
    refine ⟨n, qs, cc, fun φ hφ x => ?_⟩
    refine (hh φ hφ x).trans ?_
    rw [hF φ hφ, MAx2.Jet.evQ_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [MAx2.Jet.evQ_mul, MAx2.Jet.ev_Phi P hφ]
  choose n qs cc hcc using hJ
  refine ⟨Finset.univ.sup fun a => Finset.univ.sup (qs a),
    fun q ω a => ∑ t ∈ Finset.univ.filter (fun t => qs a t = q), evQ P (cc a t) ω, fun φ hφ ω a => ?_⟩
  rw [hcc a φ hφ ω]
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin (n a))),
      qs a t ∈ Finset.range ((Finset.univ.sup fun a => Finset.univ.sup (qs a)) + 1) := fun t _ =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.le_sup (f := qs a) (Finset.mem_univ t)).trans
      (Finset.le_sup (f := fun a => Finset.univ.sup (qs a)) (Finset.mem_univ a))))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.1 ht).2]
end Formalism.FourierDecayAlt.P.MAx3
