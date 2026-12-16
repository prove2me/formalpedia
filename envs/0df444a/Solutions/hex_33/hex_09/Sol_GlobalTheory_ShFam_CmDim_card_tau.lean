-- Prove2me | solution 1 for GlobalTheory.ShFam.CmDim.card_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:12:16.06742+00:00
-- url     : https://prove2.me/submissions/c74d6ab0-8815-405d-b7a7-b2a1d0e542bc

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Theorems.hex_81.hex_e1.Thm_GlobalTheory_ShFam_CmDim_finrank_host
import Theorems.hex_e4.hex_cd.Thm_GlobalTheory_ShFam_CmDim_two_mul_card_psi
import Theorems.hex_cf.hex_91.Thm_GlobalTheory_PinNum_finrank_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CmDim
namespace GlobalTheory.ShFam.CmDim
theorem _root_.solution (D : D7) : Fintype.card D.what₂.Tau = Module.finrank ℚ D.host.E / 2 := by
  have h1 := two_mul_card_psi D.R.toFrame
  have h2 := Nat.card_congr D.eTau
  rw [Nat.card_eq_fintype_card] at h2
  have h3 := finrank_host D
  omega
end GlobalTheory.ShFam.CmDim
