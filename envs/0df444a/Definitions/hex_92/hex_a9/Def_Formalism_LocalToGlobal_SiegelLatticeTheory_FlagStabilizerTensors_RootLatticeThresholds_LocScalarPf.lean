-- Prove2me | Definitions.hex_92.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:03:44.837104+00:00
-- url     : https://prove2.me/theorems/92a91a89-a15d-50b9-a747-4f36080402df
-- title:
--   Loc Scalar Pf
-- statement:
--   Definitions and structural lemmas for Loc Scalar Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocScalarPf.lean

import Mathlib
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
namespace Formalism.L2.SG.Pf.WuDec
section Facts
open Classical Formalism.L2.SG.Pf.WFL
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def Hfix (v : InfinitePlace X.B.I.F) : Set (Formalism.REAL.UJ (X.B.I.ε v)) :=
  {g | (∀ a, uMat g *ᵥ rv X.B.I v (X.eR a) = rv X.B.I v (X.eR a)) ∧
    (∀ a, uMat g *ᵥ rv X.B.I v (X.fR a) = rv X.B.I v (X.fR a)) ∧ uMat g *ᵥ rv X.B.I v (X.zR u) = rv X.B.I v (X.zR u)}
end Facts
section K1
open Classical Formalism.L2.SG.Pf.WFL
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end K1
section Schur
open Classical
variable {D : D7} (X : HidaSetting D)
end Schur
section Main
open Classical Formalism.L2.SG.SplitPrimeNormLemmas
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Main
end Formalism.L2.SG.Pf.WuDec


