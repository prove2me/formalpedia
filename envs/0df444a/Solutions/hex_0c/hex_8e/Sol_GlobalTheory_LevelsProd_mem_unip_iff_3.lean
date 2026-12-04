-- Prove2me | solution 3 for GlobalTheory.LevelsProd.mem_unip_iff
-- status  : ACCEPTED   (prove)
-- author  : @henry
-- created : 2026-12-04T14:47:55.384724+00:00
-- url     : https://prove2.me/submissions/2ab5375c-aaf9-4cec-b1eb-c6318cc68146

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_ca.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelsProd
variable {κ κ' : Type} [CommRing κ] [CommRing κ'] {r : ℕ}

theorem solution (u : GL (Fin r) κ) :
    u ∈ unip κ r ↔ (∀ a, u.val a a = 1) ∧ ∀ a c, c < a → u.val a c = 0 := by
  simp [unip, Formalism.L2.DIV.blockTri, Matrix.BlockTriangular, and_comm]
