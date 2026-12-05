-- Prove2me | solution 1 for GlobalTheory.TransportUnique.fix_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:08:10.964402+00:00
-- url     : https://prove2.me/submissions/72bb173b-caca-456f-8d5a-09d36c2f6fa5

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_60.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometryTransportUniqueModStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.TransportUnique
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {A : Type} [CommRing A]
theorem solution {m n : ℕ} {e : A} {B : Matrix (Fin m) (Fin n) A} {k : Matrix (Fin m) (Fin m) A}
    (h : e • k = e • (1 : Matrix (Fin m) (Fin m) A)) (hB : e • B = B) : k * B = B := by
  rw [← hB, Matrix.mul_smul, ← Matrix.smul_mul, h, Matrix.smul_mul, Matrix.one_mul]
