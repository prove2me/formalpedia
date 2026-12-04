-- Prove2me | Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:25:09.35416+00:00
-- url     : https://prove2.me/theorems/42a7a25b-ed2b-5677-b5e2-868ab5c542fa
-- title:
--   Dual Weyl Eq Span Col Prod
-- statement:
--   Definitions and structural lemmas for Dual Weyl Eq Span Col Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility
def gdet (R : Type) [CommRing R] (n : ℕ) : MvPolynomial (Fin n × Fin n) R :=
  (Matrix.of fun a s : Fin n => (X (a, s) : MvPolynomial (Fin n × Fin n) R)).det
theorem colLen_le {n : ℕ} {Y : YoungDiagram} (hY : Y.colLen 0 ≤ n) (c : Fin (Y.rowLen 0)) : Y.colLen c ≤ n :=
  (Y.colLen_anti 0 c (Nat.zero_le _)).trans hY
def colProd (R : Type) [CommRing R] (n : ℕ) (Y : YoungDiagram) (hY : Y.colLen 0 ≤ n)
    (J : ∀ c : Fin (Y.rowLen 0), Fin (Y.colLen c) ↪o Fin n) : MvPolynomial (Fin n × Fin n) R :=
  bideterminant R (fun c : Fin (Y.rowLen 0) => Y.colLen c) (colLen_le hY) (fun c => J c)
end GlobalTheory.WeylMinorDual


