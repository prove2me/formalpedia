-- Prove2me | Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:46:17.184295+00:00
-- url     : https://prove2.me/theorems/7c47c5d3-8035-521e-b2a8-a5dc21e5fde1
-- title:
--   Mem Ext Lat Of Mem Loc P
-- statement:
--   Definitions and structural lemmas for Mem Ext Lat Of Mem Loc P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemExtLatOfMemLocP.lean

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
namespace GlobalTheory.ExtLatMatrix
variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {L Γ : Type} [Field L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {σ : K →+* L}
end GlobalTheory.ExtLatMatrix


