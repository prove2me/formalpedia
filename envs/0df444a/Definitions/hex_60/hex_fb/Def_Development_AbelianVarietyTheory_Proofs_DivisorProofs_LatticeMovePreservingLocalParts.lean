-- Prove2me | Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMovePreservingLocalParts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMovePreservingLocalParts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:40:00.634784+00:00
-- url     : https://prove2.me/theorems/60fbd9bc-6666-5037-9ab9-e0b3cd9f06b0
-- title:
--   Lattice Move Preserving Local Parts
-- statement:
--   Definitions and structural lemmas for Lattice Move Preserving Local Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeMovePreservingLocalParts.lean

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
namespace GlobalTheory.SemilocalBasis
def awayFrom {R : Type} [CommRing R] [IsDomain R] (SB : Finset (HeightOneSpectrum R)) :
    Submonoid R where
  carrier := {s | s ≠ 0 ∧ ∀ P ∈ SB, s ∉ P.asIdeal}
  one_mem' := ⟨one_ne_zero, fun P _ h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_ne_zero ha.1 hb.1, fun P hP h =>
    (P.isPrime.mem_or_mem h).elim (ha.2 P hP) (hb.2 P hP)⟩
end GlobalTheory.SemilocalBasis


