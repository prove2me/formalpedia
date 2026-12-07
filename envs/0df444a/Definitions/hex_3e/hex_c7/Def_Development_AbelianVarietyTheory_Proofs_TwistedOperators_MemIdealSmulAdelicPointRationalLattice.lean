-- Prove2me | Definitions.hex_3e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIdealSmulAdelicPointRationalLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIdealSmulAdelicPointRationalLattice
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T20:57:28.843776+00:00
-- url     : https://prove2.me/theorems/3ec703d0-af5e-525c-8ac9-59df644333e4
-- title:
--   Mem Ideal Smul Adelic Point Rational Lattice
-- statement:
--   Definitions and structural lemmas for Mem Ideal Smul Adelic Point Rational Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIdealSmulAdelicPointRationalLattice.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SepLatIdeal
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end General
end GlobalTheory.SepLatIdeal
end


