-- Prove2me | Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagUniformiserConjTransposeInvMemUpperParahoric
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagUniformiserConjTransposeInvMemUpperParahoric
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:22.777868+00:00
-- url     : https://prove2.me/theorems/81c1e234-1eb3-51c3-8deb-2062685e36d9
-- title:
--   Diag Uniformiser Conj Transpose Inv Mem Upper Parahoric
-- statement:
--   Definitions and structural lemmas for Diag Uniformiser Conj Transpose Inv Mem Upper Parahoric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DiagUniformiserConjTransposeInvMemUpperParahoric.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.BlockType GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BlockConj
open Matrix
open Formalism.UG (bc GLint)
section Pure
variable {K : Type} [Field K] {n : ℕ}
variable (v : Valuation K (WithZero (Multiplicative ℤ))) {r : ℕ} {ϖ : K}
end Pure
section Place
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end Place
end GlobalTheory.BlockConj
namespace GlobalTheory.BlockConj
open Formalism.UG (GLint)
end GlobalTheory.BlockConj


