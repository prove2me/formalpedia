-- Prove2me | Definitions.hex_ef.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansion
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:43:06.688615+00:00
-- url     : https://prove2.me/theorems/ef54aa7b-b35d-52ad-842d-594efc1ebc98
-- title:
--   Quantum Determinant Coefficients Expansion
-- statement:
--   Definitions and structural lemmas for Quantum Determinant Coefficients Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantCoefficientsExpansion.lean

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Theorems.hex_09.hex_58.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_coeff_qdetPoly_top
import Theorems.hex_78.hex_96.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_apply
import Theorems.hex_79.hex_1b.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_qdetPoly
import Theorems.hex_fc.hex_ab.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_natDegree_qdetPoly_le
import Theorems.hex_bf.hex_34.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_prod_linear
import Theorems.hex_a9.hex_53.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_sum_fin_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.RgCOBlock
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GroundTheory.BlockD.FourierDecayAlt.GaugeExists (qdetPoly tmPoly evU evU_apply evU_qdetPoly natDegree_qdetPoly_le
  coeff_qdetPoly_top prod_linear sum_fin_cast)
section Poly
variable {A : Type} [Ring A] [Algebra ℂ A]
end Poly
end GlobalTheory.CompanionTheory.RgCOBlock


