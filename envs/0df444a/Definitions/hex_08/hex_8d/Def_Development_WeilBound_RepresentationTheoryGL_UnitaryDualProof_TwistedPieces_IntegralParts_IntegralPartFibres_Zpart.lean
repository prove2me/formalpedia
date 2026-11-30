-- Prove2me | Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:03:10.110935+00:00
-- url     : https://prove2.me/theorems/088d58c3-2004-5809-9d83-a80497c5e10a
-- title:
--   Zpart
-- statement:
--   Definitions and structural lemmas for Zpart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/IntegralPartFibres/Zpart.lean

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
namespace PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def CC (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) := ZN Z ∩ Bz Z
open Classical in

def zpart (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) : Matrix (Fin n) (Fin n) k :=
  if h : ∃ c ∈ Z, IsNilpotent (x - c) then h.choose else 0
structure IsLat (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (L : AddSubgroup (Matrix (Fin n) (Fin n) k)) : Prop where
  sub : (L : Set (Matrix (Fin n) (Fin n) k)) ⊆ Z
  cpt : IsCompact (L : Set (Matrix (Fin n) (Fin n) k))
  nhd : ∃ U : Set (Matrix (Fin n) (Fin n) k), IsOpen U ∧ (0 : Matrix (Fin n) (Fin n) k) ∈ U ∧ U ∩ Z ⊆ L
  int : ∀ a : k, ValuativeRel.valuation k a ≤ 1 → ∀ x ∈ L, a • x ∈ L
end PositivityTheory.RgUd.TP.Nil.Fib1


