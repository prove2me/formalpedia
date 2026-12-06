-- Prove2me | Definitions.hex_97.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharValueSplitPrimeNotRootOfUnityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharValueSplitPrimeNotRootOfUnityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:08:55.011148+00:00
-- url     : https://prove2.me/theorems/97b37793-ddf6-5e04-9df4-f0030037bdf8
-- title:
--   Hecke Char Value Split Prime Not Root Of Unity Statement
-- statement:
--   Definitions and structural lemmas for Hecke Char Value Split Prime Not Root Of Unity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeCharValueSplitPrimeNotRootOfUnityStatement.lean

import Mathlib
import Definitions.hex_b3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharValueSplitPrimeNotRootOfUnity
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar


