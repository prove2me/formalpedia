-- Prove2me | Definitions.hex_f3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeExpNegOneOfLtOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeExpNegOneOfLtOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:52:02.691475+00:00
-- url     : https://prove2.me/theorems/f3878b5b-6014-5cb1-b13b-c9f8577a0fa0
-- title:
--   Le Exp Neg One Of Lt One
-- statement:
--   Definitions and structural lemmas for Le Exp Neg One Of Lt One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LeExpNegOneOfLtOne.lean

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteImageHeckeSetSplitPlaceCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TSetDenom
open GlobalTheory.TSetFinCong (IntM)
section Local
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
end Local
section Glob
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open ReciprocityTheory.Aut
local notation3 "L⁺" => maximalRealSubfield L
end Glob
end GlobalTheory.TSetDenom


