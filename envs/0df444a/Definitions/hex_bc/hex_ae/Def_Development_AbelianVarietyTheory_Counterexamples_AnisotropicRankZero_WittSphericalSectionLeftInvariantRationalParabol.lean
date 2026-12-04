-- Prove2me | Definitions.hex_bc.hex_ae.Def_Development_AbelianVarietyTheory_Counterexamples_AnisotropicRankZero_WittSphericalSectionLeftInvariantRationalParabol
-- name    : Development_AbelianVarietyTheory_Counterexamples_AnisotropicRankZero_WittSphericalSectionLeftInvariantRationalParabol
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:56:22.10175+00:00
-- url     : https://prove2.me/theorems/bcaeb8c9-132e-5875-948b-8a29ea921eb0
-- title:
--   Witt Spherical Section Left Invariant Rational Parabol
-- statement:
--   Definitions and structural lemmas for Witt Spherical Section Left Invariant Rational Parabol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AnisotropicRankZero/WittSphericalSectionLeftInvariantRationalParabol.lean

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AnisotropicResidueNonvanishing
variable {D : D7} {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
end GlobalTheory.AnisotropicResidueNonvanishing
end


