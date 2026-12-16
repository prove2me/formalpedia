-- Prove2me | Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalGenusBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalGenusBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:28:37.096493+00:00
-- url     : https://prove2.me/theorems/1fc93222-e534-56a8-a295-65d4498332ee
-- title:
--   Minimal Genus Bound
-- statement:
--   Definitions and structural lemmas for Minimal Genus Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinimalGenusBound.lean

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_86.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorMemSpanTwistedTraceImage
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeepsCuspLatticeNorm
import Definitions.hex_d4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenDomainWeightBoundStatement
import Definitions.hex_de.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightParameterStrictAntitoneStatement
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeBoundsForFamilyStatement
import Definitions.hex_51.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelCharacterBoundStatement
import Definitions.hex_39.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositive
import Definitions.hex_fa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorCast
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.AllWt GlobalTheory.LevDesc
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
namespace GlobalTheory.CovGminTop
section Abstract
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Abstract
section Point
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
end Point
end GlobalTheory.CovGminTop


