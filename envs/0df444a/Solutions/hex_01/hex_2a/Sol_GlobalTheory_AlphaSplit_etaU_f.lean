-- Prove2me | solution 1 for GlobalTheory.AlphaSplit.etaU_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:44:57.777599+00:00
-- url     : https://prove2.me/submissions/174b06fb-6322-4252-9f39-820138d354cf

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_21.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFinPartILocFEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlphaSplit
open Neutral.B1 Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2.SplitChar
variable {D : D7}
namespace GlobalTheory.AlphaSplit
theorem _root_.solution {χ : HChar D.host.E} (hχ : IsEtaT D.host χ) (x : (AE D)ˣ) : (etaU hχ).f x = χ.1 (finIdl D x) := rfl
end GlobalTheory.AlphaSplit
