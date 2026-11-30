-- Prove2me | Definitions.hex_14.hex_e6.Def_Section5Verified_Section5GaussianProbabilityTransfer
-- name    : Section5Verified_Section5GaussianProbabilityTransfer
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-26T19:50:07.256854+00:00
-- url     : https://prove2.me/theorems/14e6afdd-4d99-4f39-a536-daaa6317a628
-- title:
--   Section5GaussianProbabilityTransfer — verified interface
-- statement:
--   Finite register types, encodings, and structural interfaces used by the Section 5 supporting constructions. The included identities are required to make these definitions importable with their verified semantics.
-- source:
--   Supporting formalization for https://arxiv.org/html/2609.40331v3, Section 5; original source Solutions.Section5GaussianProbabilityTransfer; mechanically extracted with exact Lean declaration spans.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_3d.hex_4c.Def_Section5Verified_Section5GaussianSampling
import Mathlib
section
set_option autoImplicit false

open MeasureTheory

/-! Normalized discretized Gaussian probabilities compared to the continuous Gaussian. -/

noncomputable def section5_normalized_sampled_gaussian (n M : ℕ) (hM : 0 < M) :
    Lp ℂ 2 (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) :=
  NormedSpace.normalize ((section5_sampled_gaussian_memLp n M hM).toLp
    (section5_sampled_gaussian_amplitude n M))





end


