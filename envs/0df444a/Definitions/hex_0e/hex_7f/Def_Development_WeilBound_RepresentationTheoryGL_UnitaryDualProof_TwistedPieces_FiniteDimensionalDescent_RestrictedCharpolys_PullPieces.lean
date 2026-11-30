-- Prove2me | Definitions.hex_0e.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PullPieces
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PullPieces
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:03:04.319182+00:00
-- url     : https://prove2.me/theorems/0e7fd0f5-9f53-5fd4-a573-794eb9b5183e
-- title:
--   Pull Pieces
-- statement:
--   Definitions and structural lemmas for Pull Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PullPieces.lean

import Definitions.hex_91.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_PieceGood
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic.Whittaker
namespace PositivityTheory.RgUd.TP.Desc.Restr
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def Fr (k : Type) (p c : ℕ) : Type := k
instance (p c : ℕ) : AddCommGroup (Fr k p c) := inferInstanceAs (AddCommGroup k)
instance (p c : ℕ) : TopologicalSpace (Fr k p c) := inferInstanceAs (TopologicalSpace k)
def frMod (p c : ℕ) [Fact p.Prime] [CharP k p] : Module k (Fr k p c) :=
  Module.compHom k (iterateFrobenius k p c)
structure PhiData {n N : ℕ} (q : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
    (Z' : Subalgebra k (Matrix (Fin N) (Fin N) k)) (φ : Matrix (Fin n) (Fin n) k →+* Matrix (Fin N) (Fin N) k)
    (e : (Fin n → k) ≃+ (Fin N → k)) : Prop where
  inj : Function.Injective φ
  emb : Topology.IsClosedEmbedding φ
  econt : Continuous e
  econt' : Continuous e.symm
  intertw : ∀ x v, e (x *ᵥ v) = φ x *ᵥ e v
  carrier : (Z' : Set (Matrix (Fin N) (Fin N) k)) = φ '' (Z : Set (Matrix (Fin n) (Fin n) k))
  cen : Bz Z' = φ '' Bz Z
  gz : ∀ g' : GL (Fin N) k, g' ∈ Gz Z' ↔ ∃ g ∈ Gz Z, φ g.val = g'.val
  scal : ∀ a : k, φ (algebraMap k _ (a ^ q)) = algebraMap k _ a
  cr : CR Z'
  mu : mu Z' = mu Z
  roots : HasRoots Z' q
  nil : NilBound Z' q
variable (k)
def FinDim : Prop := ∀ (p c : ℕ) [Fact p.Prime] [CharP k p],
  letI := frMod (k := k) p c
  FiniteDimensional k (Fr k p c) ∧ 0 < Module.finrank k (Fr k p c)
def PhiEx : Prop := ∀ (p c : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
  n ≤ p ^ c → ∃ (N : ℕ) (Z' : Subalgebra k (Matrix (Fin N) (Fin N) k)) (φ : Matrix (Fin n) (Fin n) k →+* Matrix (Fin N) (Fin N) k)
    (e : (Fin n → k) ≃+ (Fin N → k)), PhiData (p ^ c) Z Z' φ e
def RestrL : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
    ∃ (N q : ℕ) (Z' : Subalgebra k (Matrix (Fin N) (Fin N) k)), CR Z' ∧ mu Z' = mu Z ∧ (∃ c : ℕ, q = p ^ c) ∧
      HasRoots Z' q ∧ NilBound Z' q ∧ ∀ χ : k[X], ∃ l : List k[X],
        (∀ χ' ∈ l, ∃ (m : ℕ) (F' : Fin m → Set (Matrix (Fin N) (Fin N) k)), IsPieces Z' χ' F' ∧ ∀ i, Good Z' (F' i)) →
        ∃ (m : ℕ) (F : Fin m → Set (Matrix (Fin n) (Fin n) k)), IsPieces Z χ F ∧ ∀ i, Good Z (F i)
def PullPieces : Prop :=
  ∀ {n N q : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (Z' : Subalgebra k (Matrix (Fin N) (Fin N) k))
    (φ : Matrix (Fin n) (Fin n) k →+* Matrix (Fin N) (Fin N) k) (e : (Fin n → k) ≃+ (Fin N → k)), CR Z →
    PhiData q Z Z' φ e → ∀ χ : k[X], ∃ l : List k[X],
        (∀ χ' ∈ l, ∃ (m : ℕ) (F' : Fin m → Set (Matrix (Fin N) (Fin N) k)), IsPieces Z' χ' F' ∧ ∀ i, Good Z' (F' i)) →
        ∃ (m : ℕ) (F : Fin m → Set (Matrix (Fin n) (Fin n) k)), IsPieces Z χ F ∧ ∀ i, Good Z (F i)
end PositivityTheory.RgUd.TP.Desc.Restr


