-- Prove2me | Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCell
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCell
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:42:26.89447+00:00
-- url     : https://prove2.me/theorems/76540713-5f99-56ea-b80c-84a943881fd8
-- title:
--   Polyhedral Polarisation Face Cut Is Cell
-- statement:
--   Definitions and structural lemmas for Polyhedral Polarisation Face Cut Is Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolyhedralPolarisationFaceCutIsCell.lean

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_90.hex_30.Thm_GlobalTheory_PolFan_isCone_mulForm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
namespace GlobalTheory.PolFan.FaceCutCell
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {ψ : InvFun (𝓞 E)}
  {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X]
example : IsCell id (InvFun.minVal ℤ) ![mulForm] := isCone_mulForm.isCell
end GlobalTheory.PolFan.FaceCutCell


