-- Prove2me | Definitions.hex_92.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralsTermsOneDoubleCoset
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralsTermsOneDoubleCoset
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:56.727826+00:00
-- url     : https://prove2.me/theorems/9238b908-441f-50eb-a212-db9208e69705
-- title:
--   Orbital Integrals Terms One Double Coset
-- statement:
--   Definitions and structural lemmas for Orbital Integrals Terms One Double Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitalIntegralsTermsOneDoubleCoset.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_f8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameNormal
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Definitions.hex_bb.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPfRat
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCosetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace GlobalTheory.CosetOrbital
open Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.Pf.FormTranspose
variable {D : D7} (X : HidaSetting D)
end GlobalTheory.CosetOrbital
namespace GlobalTheory.CosetOrbital
open Formalism.L2.SG.Pf.FormTranspose
end GlobalTheory.CosetOrbital
namespace GlobalTheory.CosetOrbital
open Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.Pf.FormTranspose Set
variable {D : D7} (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
end GlobalTheory.CosetOrbital
namespace GlobalTheory.CosetOrbital
open Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.Pf.FormTranspose
end GlobalTheory.CosetOrbital


