-- Prove2me | Definitions.hex_ae.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInertFactorizationUnitaryLatticeStabi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInertFactorizationUnitaryLatticeStabi
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:38.367882+00:00
-- url     : https://prove2.me/theorems/aed9bf56-85bb-51ea-b051-acaff46f8092
-- title:
--   Exists Split Inert Factorization Unitary Lattice Stabi
-- statement:
--   Definitions and structural lemmas for Exists Split Inert Factorization Unitary Lattice Stabi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitInertFactorizationUnitaryLatticeStabi.lean

import Mathlib
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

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
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
namespace GlobalTheory.UnitaryFactor
section Glue
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
def glue (e : A) (X Y : Matrix n n A) : Matrix n n A := e • X + (1 - e) • Y
end Glue
end GlobalTheory.UnitaryFactor
namespace GlobalTheory.UnitaryFactor
end GlobalTheory.UnitaryFactor


