-- Prove2me | Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:20:22.129647+00:00
-- url     : https://prove2.me/theorems/ef519221-4511-5bcb-906f-8020d3ba1478
-- title:
--   Exists Tensor Value Of Triangular Law
-- statement:
--   Definitions and structural lemmas for Exists Tensor Value Of Triangular Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
namespace GlobalTheory.TensorValue
open Formalism.L2.LamCM
def detPol (n : ℕ) (K : Type) [CommRing K] : Pol n K := (Matrix.of fun a s : Fin n => (X (a, s) : Pol n K)).det
def blockDet (K : Type) [CommRing K] {T : Type} (N : T → ℕ) (t : T) : MvPolynomial (FrVar N) K :=
  (Matrix.of fun i k : Fin (N t) => (X ⟨t, (k, i)⟩ : MvPolynomial (FrVar N) K)).det
end GlobalTheory.TensorValue
namespace GlobalTheory.TensorValue
open Formalism.L2.LamCM
def bval {n : ℕ} (la : Fin n → ℕ) {S : Type} [CommRing S] (i : Idx la) (w : Matrix (Fin n) (Fin n) S) : S :=
  DualWeyl.evalAt w (map (Int.castRingHom S) (intVec la i))
section Slice
variable {T : Type} [Fintype T] [DecidableEq T] (N : T → ℕ) (la : ∀ t, Fin (N t) → ℕ) (K : Type) [Field K]
  [CharZero K]
end Slice
def tpoly {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} (la : ∀ t, Fin (N t) → ℕ) {K : Type} [CommRing K]
    (x : TIdx la → K) : MvPolynomial (FrVar N) K :=
  ∑ I : TIdx la, C (x I) * ∏ t, rename (fun v : Fin (N t) × Fin (N t) => (⟨t, (v.2, v.1)⟩ : FrVar N))
    (map (Int.castRingHom K) (intVec (la t) (I t)))
end GlobalTheory.TensorValue
namespace GlobalTheory.TensorValue
open Formalism.L2.LamCM
end GlobalTheory.TensorValue
end


