-- Prove2me | Definitions.hex_b0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_OpenSlice
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_OpenSlice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:58.529974+00:00
-- url     : https://prove2.me/theorems/b0417bb5-584a-579d-a1ab-d0b33d33df42
-- title:
--   Open Slice
-- statement:
--   Definitions and structural lemmas for Open Slice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/OpenSlice.lean

import Definitions.hex_f5.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_IsClosedGzS
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic
namespace PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def Lc (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (m : ℕ) : Subgroup (GL (Fin n) k) :=
  GzS Z ⊓ GLnLocal.congruenceSubgroup k n m
def IndexSym : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ g ∈ Gz Z, ∃ c : ℕ, ∀ m ≥ c, ∀ m' ≥ m + c,
    Lc Z m' ≤ Lc Z m ⊓ (Lc Z m).map (MulAut.conj g).toMonoidHom ∧
    (Lc Z m').relIndex ((Lc Z m).map (MulAut.conj g).toMonoidHom) = (Lc Z m').relIndex (Lc Z m) ∧
    (Lc Z m').relIndex (Lc Z m) ≠ 0
def OpenSlice : Prop :=
  ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → ∀ (s : Matrix (Fin n) (Fin n) k)
    (F : Set (Matrix (Fin n) (Fin n) k)) (P : k[X]), IsClosed F → F ⊆ Bz Z →
    (∀ g ∈ Gz Z, ∀ x ∈ F, g.val * x * g⁻¹.val ∈ F) →
    (∀ x ∈ F, aeval x P ∈ F ∧ Module.End.IsSemisimple (Matrix.toLin' (aeval x P)) ∧ IsNilpotent (x - aeval x P) ∧
      ∃ g ∈ Gz Z, g.val * aeval x P * g⁻¹.val = s) →
    ∀ y₀ ∈ F, aeval y₀ P = s → ∀ j : ℕ, ∃ U ∈ nhds y₀, ∀ x ∈ U ∩ F, ∃ l ∈ Lc Z j, aeval (l⁻¹.val * x * l.val) P = s
end PositivityTheory.RgUd.T.Desc.SLT


