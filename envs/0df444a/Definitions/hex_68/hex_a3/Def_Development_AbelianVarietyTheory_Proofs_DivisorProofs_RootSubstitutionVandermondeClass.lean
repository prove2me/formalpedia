-- Prove2me | Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:38:50.227421+00:00
-- url     : https://prove2.me/theorems/68a33297-900b-53a2-a5e9-b9f52ba82fc3
-- title:
--   Root Substitution Vandermonde Class
-- statement:
--   Definitions and structural lemmas for Root Substitution Vandermonde Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RelabDRVdm
open Classical
variable {D : D7} (O : Setup D)
abbrev gF (τ : D.what₂.Tau) (a b : Fin O.N) : MvPolynomial (GlobalTheory.ShFam.Pad.Letter O.S.Dw) ℝ :=
  if a < b ∧ (b : ℕ) < O.j then X (GlobalTheory.RelabDR.rootL O (τ, b)) - X (GlobalTheory.RelabDR.rootL O (τ, a)) else 1
abbrev hF (τ : D.what₂.Tau) (a b : Fin O.N) : MvPolynomial (GlobalTheory.ShFam.Pad.Letter O.S.Dw) ℝ :=
  if a < b ∧ O.j ≤ (a : ℕ) then X (GlobalTheory.RelabDR.rootL O (τ, a)) - X (GlobalTheory.RelabDR.rootL O (τ, b)) else 1
end GlobalTheory.RelabDRVdm
end


