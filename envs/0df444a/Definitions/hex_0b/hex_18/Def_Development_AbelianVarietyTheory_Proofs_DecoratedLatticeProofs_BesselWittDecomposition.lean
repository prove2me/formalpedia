-- Prove2me | Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselWittDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselWittDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T22:28:06.384762+00:00
-- url     : https://prove2.me/theorems/0b18ccdc-e462-5007-adac-c836d34e3151
-- title:
--   Bessel Witt Decomposition
-- statement:
--   Definitions and structural lemmas for Bessel Witt Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselWittDecomposition.lean

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_79.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_ModelFrames
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Definitions.hex_07.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjective
import Definitions.hex_26.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrixStatement
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceEqSumLocalTracesAbovePrime
import Theorems.hex_73.hex_71.Thm_GlobalTheory_BesselCompare_compare
import Theorems.hex_5e.hex_f9.Thm_GlobalTheory_FockCompare_compare
import Theorems.hex_ea.hex_1c.Thm_GlobalTheory_VolHeckeCompare_compare
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_04.hex_84.Thm_P2M_GlobalTheory_LocMod_Witness_e___89d131067e11

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel Filter Topology
open GlobalTheory.LocMod GlobalTheory.LocMod.Witness GlobalTheory.IndefiniteRowSideFullHecke.ModelFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FlatFBCompare
section Val
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
end Val
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem ι_mul (p : Place D k) (x y : k) : p.ι (x * y) = p.ι x * p.ι y := by
  conv_lhs => rw [← p.π_ι x, ← p.π_ι y, ← RingHom.map_mul, p.ι_π, ← mul_assoc, e_ι]
theorem ι_one (p : Place D k) : p.ι 1 = p.e := by rw [← p.π.map_one, p.ι_π, mul_one]
theorem π_e (p : Place D k) : p.π p.e = 1 := by rw [← ι_one, p.π_ι]
def compare {k' : Type} [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k']
    (p : Place D k) (p' : Place D k') (h : p'.e = p.e) : k →+* k' where
  toFun x := p'.π (p.ι x)
  map_one' := by rw [ι_one, ← h, π_e]
  map_mul' x y := by rw [ι_mul, RingHom.map_mul]
  map_zero' := by rw [map_zero, RingHom.map_zero]
  map_add' x y := by rw [map_add, RingHom.map_add]
variable {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z'] {S T : HSp D}
section Scal
variable {K : Type} [Field K] {γ t : Kˣ} {s : K} {σ : ℕ}
end Scal
section Frames
variable {q : GlobalTheory.FinPl.SplitPt D k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {σ : ℕ}
  {γ t : kˣ} {s : k} (hγ : (γ : k) = (Place.ofSplitPt q).xi) (ht : (t : k) = s * γ ^ (σ + 1))
include hγ ht
end Frames
section Local
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
def dg (n : Type) [DecidableEq n] (c : ℕ) (r : kˣ) : Matrix (n ⊕ Fin c) (n ⊕ Fin c) k :=
  diagonal (Sum.elim (fun _ => 1) fun i => (r : k) ^ i.val)
variable [MeasurableSpace k] [BorelSpace k] {c : ℕ}
end Local
section Change
variable {q : GlobalTheory.FinPl.SplitPt D k} {n : Type} [Fintype n] [DecidableEq n] {σ : ℕ} {γ γ' t : kˣ}
end Change
def ren (n : Type) [DecidableEq n] (A B : Type) (a : k) : Matrix (n ⊕ A) (n ⊕ B) k :=
  fromBlocks 1 0 0 (Matrix.of fun _ _ => a)
section Rename₂
variable {n m A B : Type} [Fintype n] [DecidableEq n] [Unique A] [Unique B] (a : k)
end Rename₂
end GlobalTheory.FlatFBCompare
end


