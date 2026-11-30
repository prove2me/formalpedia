-- Prove2me | Definitions.hex_91.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_PieceGood
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_PieceGood
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:51.271604+00:00
-- url     : https://prove2.me/theorems/91554324-5066-5364-b69b-72dc67c2d281
-- title:
--   Piece Good
-- statement:
--   Definitions and structural lemmas for Piece Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/PieceGood.lean

import Definitions.hex_4d.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace PositivityTheory.RgUd.TP.Desc
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def primIdem (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) :=
  {e | e ∈ Z ∧ IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ f ∈ Z, IsIdempotentElem f → f * e = f → f = 0 ∨ f = e}
def cenSub (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))).toSubmodule
def mu (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : ℕ :=
  ∑ᶠ e ∈ primIdem Z, Module.finrank k ((cenSub Z).map (LinearMap.mulLeft k e)) /
    Module.finrank k (Z.toSubmodule.map (LinearMap.mulLeft k e))
def Good (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (F : Set (Matrix (Fin n) (Fin n) k)) : Prop :=
  (∃ c ∈ Z, ∀ x ∈ F, IsNilpotent (x - c)) ∨
    ∃ (N : ℕ) (S : Subalgebra k (Matrix (Fin N) (Fin N) k)), CR S ∧ mu S < mu Z ∧ (Van S → FibVan Z F)
def HasRoots (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (q : ℕ) : Prop := ∀ a : k, ∃ w ∈ Z, w ^ q = algebraMap k _ a
def NilBound (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (q : ℕ) : Prop := ∀ y ∈ Bz Z, IsNilpotent y → y ^ q = 0
variable (k)
def Restr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z →
    ∃ (N q : ℕ) (Z' : Subalgebra k (Matrix (Fin N) (Fin N) k)), CR Z' ∧ mu Z' = mu Z ∧ (∃ c : ℕ, q = p ^ c) ∧
      HasRoots Z' q ∧ NilBound Z' q ∧ ∀ χ : k[X], ∃ l : List k[X],
        (∀ χ' ∈ l, ∃ (m : ℕ) (F' : Fin m → Set (Matrix (Fin N) (Fin N) k)), IsPieces Z' χ' F' ∧ ∀ i, Good Z' (F' i)) →
        ∃ (m : ℕ) (F : Fin m → Set (Matrix (Fin n) (Fin n) k)), IsPieces Z χ F ∧ ∀ i, Good Z (F i)
def PieceGood : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p], PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k) →
    ∀ (N q : ℕ) (Z : Subalgebra k (Matrix (Fin N) (Fin N) k)), CR Z → (∃ c : ℕ, q = p ^ c) → HasRoots Z q →
      NilBound Z q → ∀ χ : k[X], ∃ (m : ℕ) (F : Fin m → Set (Matrix (Fin N) (Fin N) k)), IsPieces Z χ F ∧ ∀ i, Good Z (F i)
end PositivityTheory.RgUd.TP.Desc


