-- Prove2me | Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:33:42.641612+00:00
-- url     : https://prove2.me/theorems/6511de7e-f311-5e8c-832b-7b32906ee533
-- title:
--   Pair Multiplicity Generic Unitary
-- statement:
--   Definitions and structural lemmas for Pair Multiplicity Generic Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairMultiplicityGenericUnitary.lean

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Definitions.hex_49.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreAnnApply
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
structure MorQ (T : V →ₗ[ℂ] W) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    (F1 F2 : Fin n → Fin n → Module.End ℂ W) : Prop where
  h1 : ∀ a b y, T (E1 a b y) = F1 a b (T y)
  h2 : ∀ a b y, T (E2 a b y) = F2 a b (T y)
section MorLemmas
variable {T : V →ₗ[ℂ] W} {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
end MorLemmas
def ShiftAt (n : ℕ) (lev : Fin n → ℕ) (a b : FreeAlgebra ℂ (Bool × Fin n × Fin n)) (S : Lt n → Prop) (j : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), PairRel E1 E2 →
    ∀ x : Cq n V, SuppQ S x → DegQ j x → bdq E1 E2 x = 0 →
      ∃ w : Cq n V, SuppQ (inUL lev) w ∧ DegQ (j + 1) w ∧
        liftq n (ev2 E1 E2 a) x - evB lev (c1 E1 E2) (c2 E1 E2) b x = bdq E1 E2 w
def HypAB (n : ℕ) (lev : Fin n → ℕ) (a b : FreeAlgebra ℂ (Bool × Fin n × Fin n)) (S : Lt n → Prop) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V), PairRel E1 E2 →
    (∀ l, S l → Commute (Tl E1 E2 l) (ev2 E1 E2 a)) ∧
    ∀ x : V, ∃ w : Lt n → V, ev2 E1 E2 a x - evB lev E1 E2 b x = ∑ l : Lt n, if inUL lev l then Tl E1 E2 l (w l) else 0
end GlobalTheory.CompanionTheory.PairMult.COU


