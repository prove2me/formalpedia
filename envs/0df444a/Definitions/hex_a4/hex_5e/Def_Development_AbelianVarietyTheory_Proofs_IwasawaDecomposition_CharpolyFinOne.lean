-- Prove2me | Definitions.hex_a4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyFinOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyFinOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:26:06.684421+00:00
-- url     : https://prove2.me/theorems/a45e1884-5f51-533d-90a4-c179ccf71530
-- title:
--   Charpoly Fin One
-- statement:
--   Definitions and structural lemmas for Charpoly Fin One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyFinOne.lean

import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyAllIff
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimple
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNe
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.HeightCounting.FitRho
open Formalism.L2.NR
def castQ {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) : Qbar p ≃+* Qbar q := by
  subst h; exact RingEquiv.refl _
end GlobalTheory.HeightCounting.FitRho
namespace GlobalTheory.HeightCounting.FitRho
open Formalism.L2.NR
end GlobalTheory.HeightCounting.FitRho
namespace GlobalTheory.HeightCounting.FitRho
open Formalism.L2.NR
end GlobalTheory.HeightCounting.FitRho
namespace GlobalTheory.HeightCounting
end GlobalTheory.HeightCounting


