-- Prove2me | Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankOneBaseWeightEqCmTheta
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankOneBaseWeightEqCmTheta
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T14:59:43.181767+00:00
-- url     : https://prove2.me/theorems/f8ef46c5-5977-50b4-ae6f-e5e4d9069775
-- title:
--   Rank One Base Weight Eq Cm Theta
-- statement:
--   Definitions and structural lemmas for Rank One Base Weight Eq Cm Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankOneBaseWeightEqCmTheta.lean

import Mathlib
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Theorems.hex_12.hex_ec.Thm_Formalism_L2_Pj_levelPb_exists
import Theorems.hex_bc.hex_e8.Thm_GlobalTheory_ParAtCompare_levelPb_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HalfOnRecord
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Pj.LPb Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.IndefR.FWT GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign GlobalTheory.HalfCompare GlobalTheory.CoverHalf
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Level)
open Formalism.L2.Host (PiBar)
variable {D : D7}
def designLevel (P : PiBar D.host) : Level (hostOfRecord D) :=
  IndefiniteRowSideFullHecke.HalfLevelCoefficients.levelAt D (IndefiniteRowSideFullHecke.HalfLevelCoefficients.halfOf D P.pb) ((ParAtCompare.levelPb_iff D P.pb).1 (levelPb_exists D P.pb P.pb_over))
section Rec
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def RowAt (R : RealDat D A Ks) (t : T0) {H : ModHost D} (l : Level H) : Prop :=
  ∃ (n : ℕ) (l₂ : Level H), IsCoverHalf l (R.Q t) n (coverHalf D (R.Q t)) l₂ ∧
    HalfIs R t l.Mb (coverHalf D (R.Q t)) ∧ AAPrimeToLevel l₂
end Rec
end GlobalTheory.HalfOnRecord


