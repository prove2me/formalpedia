-- Prove2me | Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowActSmulOfWeight
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowActSmulOfWeight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:29.574905+00:00
-- url     : https://prove2.me/theorems/a3db8510-5ba2-5b44-9f98-e5e15197d307
-- title:
--   Row Act Smul Of Weight
-- statement:
--   Definitions and structural lemmas for Row Act Smul Of Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowActSmulOfWeight.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
namespace GlobalTheory.RowsSign
open MvPolynomial
open scoped ComplexOrder
section General
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
def totDeg (lam : ι → DomWeight n) : ℕ := ∑ τ, ∑ j, (lam τ).natW j
variable [StarRing K]
def negSign (lam : ι → DomWeight n) : K := gramTw lam (fun _ => (-1 : Matrix (Fin n) (Fin n) K)) * (-1) ^ totDeg lam
end General
end GlobalTheory.RowsSign
namespace GlobalTheory.RowsSign
open scoped ComplexOrder InnerProductSpace
end GlobalTheory.RowsSign


