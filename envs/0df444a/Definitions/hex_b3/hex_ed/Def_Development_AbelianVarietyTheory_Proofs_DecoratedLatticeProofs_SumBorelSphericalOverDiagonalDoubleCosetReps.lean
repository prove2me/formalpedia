-- Prove2me | Definitions.hex_b3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumBorelSphericalOverDiagonalDoubleCosetReps
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumBorelSphericalOverDiagonalDoubleCosetReps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:51:08.767239+00:00
-- url     : https://prove2.me/theorems/b3edaa30-40a9-481f-ab92-b799b8425668
-- title:
--   Sum Borel Spherical Over Diagonal Double Coset Reps
-- statement:
--   Definitions and structural lemmas for Sum Borel Spherical Over Diagonal Double Coset Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumBorelSphericalOverDiagonalDoubleCosetReps.lean

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_9e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowDvdOfHermMatEq
import Definitions.hex_d4.hex_f5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeMat
import Definitions.hex_d5.hex_cd.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeComb
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
namespace GlobalTheory.BorelCosetSum
open Formalism.UG Formalism.UG.P
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open MeasureTheory ValuativeRel Matrix in
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem _root_.GlobalTheory.BorelCosetSum.unif_mem {ϖ : kˣ}
    (hϖ : valuation k (ϖ : k) = uniformizer k) : (ϖ : k) ∈ 𝒪[k] := by
  rw [Valuation.mem_integer_iff, hϖ]
  exact (uniformizer_lt_one (R := k)).le
abbrev RepIdx {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (n j : ℕ) : Type :=
  Σ S : {S : Finset (Fin n) // S.card = j}, satakePairs S.1 → satakeRes 𝒪[k] ⟨ϖ, unif_mem hϖ⟩
def cosetRep {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) {n j : ℕ} (i : RepIdx hϖ n j) : GL (Fin n) k :=
  satakeRep 𝒪[k] ⟨(ϖ : k), unif_mem hϖ⟩ ϖ.ne_zero j i
end GlobalTheory.BorelCosetSum
end


