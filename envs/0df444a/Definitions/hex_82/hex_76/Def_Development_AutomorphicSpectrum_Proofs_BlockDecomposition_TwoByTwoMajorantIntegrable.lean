-- Prove2me | Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:10.807259+00:00
-- url     : https://prove2.me/theorems/82769f5e-d5ec-5418-9437-e5ed8d26e318
-- title:
--   Two By Two Majorant Integrable
-- statement:
--   Definitions and structural lemmas for Two By Two Majorant Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace GlobalTheory.CompanionTheory.TwoByTwoMajorant
def phi (σ w : ℝ) : ℝ := |w| ^ (1 - σ) / (1 + |w|) ^ 2
def aa (σ x : ℝ) : ℝ := |x| ^ (σ - 2) / (1 + |x|) ^ 2
def bb (p : ℝ) : ℝ := 1 / (1 + |p|) ^ 2
def G0 (σ x p y u : ℝ) : ℝ := aa σ x * bb p * phi σ (u - y * p / x)
def Gi (σ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if |q.2.1| ≤ |q.1.1| then G0 σ q.1.1 q.1.2 q.2.1 q.2.2 else 0
def coord : (Fin 2 → Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.finTwoArrow (α := Fin 2 → ℝ)).trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow MeasurableEquiv.finTwoArrow)
end GlobalTheory.CompanionTheory.TwoByTwoMajorant


