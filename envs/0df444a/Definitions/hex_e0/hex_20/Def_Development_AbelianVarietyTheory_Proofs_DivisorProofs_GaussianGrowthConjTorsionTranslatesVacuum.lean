-- Prove2me | Definitions.hex_e0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianGrowthConjTorsionTranslatesVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianGrowthConjTorsionTranslatesVacuum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:58:56.435984+00:00
-- url     : https://prove2.me/theorems/e020dc42-927e-5898-9db8-5f76f31715df
-- title:
--   Gaussian Growth Conj Torsion Translates Vacuum
-- statement:
--   Definitions and structural lemmas for Gaussian Growth Conj Torsion Translates Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianGrowthConjTorsionTranslatesVacuum.lean

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ConjGrowth
section SlopeTestRemainingChoices
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ConjJet
open scoped BigOperators
def Facts (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {a d : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin d → D.host.E))
    (G : VC D a d → ℂ) (ρ : Qbar →ₐ[ℚ] ℂ) : Prop :=
  0 < area (lamConj Qbar ρ (lamOf D cc δ)) ∧ fnConj D Qbar ρ G ≠ 0 ∧
    (∀ y, LaQ D (tor0 D cc δ) L L' y → ∃ y', fnConj D Qbar ρ (U D (tor0 D cc δ) y G) =
      U D (torConj D (tor0 D cc δ) Qbar ρ) y' (fnConj D Qbar ρ G)) ∧
    ∀ x z, ‖U D (torConj D (tor0 D cc δ) Qbar ρ) x (fnConj D Qbar ρ G) z‖ ^ 2 ≤
      3 * (2 * ((fF D * a * d : ℕ) : ℝ) * D.host.rdE + 1) ^ (fF D * a * d) *
        normSq D (torConj D (tor0 D cc δ) Qbar ρ) (La D (torConj D (tor0 D cc δ) Qbar ρ) L L')
          (fnConj D Qbar ρ G) *
        Real.exp (Real.pi * (∑ τ, ∑ i, ∑ j, ‖z τ i j‖ ^ 2) / area (lamConj Qbar ρ (lamOf D cc δ)))
end SlopeTestRemainingChoices
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
end GlobalTheory.ConjGrowth


