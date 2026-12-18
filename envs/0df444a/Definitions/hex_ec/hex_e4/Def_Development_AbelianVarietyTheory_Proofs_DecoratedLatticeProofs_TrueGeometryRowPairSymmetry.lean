-- Prove2me | Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowPairSymmetry
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowPairSymmetry
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:31:37.3309+00:00
-- url     : https://prove2.me/theorems/ece40713-4167-5c53-9c73-23ecb2522445
-- title:
--   True Geometry Row Pair Symmetry
-- statement:
--   Definitions and structural lemmas for True Geometry Row Pair Symmetry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryRowPairSymmetry.lean

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_4c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLocFac
import Definitions.hex_98.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFiniteIndexStatement
import Definitions.hex_94.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFiniteIndexAltBis
import Definitions.hex_ac.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowPairIdentityStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Fam.LocLev
end GlobalTheory.Fam.LocLev
end


