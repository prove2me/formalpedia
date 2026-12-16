-- Prove2me | solution 1 for P03GraphAvoidingSubspaceColoring
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T03:26:02.569943+00:00
-- url     : https://prove2.me/submissions/b0ef0a6d-74d4-45d4-b20c-b2186f81df6f

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Definitions.hex_17.hex_74.Def_P03GraphAvoidance

open Definitions.Def_P03GraphAvoidance

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace GraphColor

/-- The quotient map induced by an avoiding subspace is a proper coloring. -/
noncomputable def quotientColoring (G : SimpleGraph V)
    (W : Submodule (ZMod 2) (V → ZMod 2)) (hW : AvoidsEdges G W) :
    G.Coloring ((V → ZMod 2) ⧸ W) :=
  SimpleGraph.Coloring.mk (fun v => Submodule.Quotient.mk (coordinate v))
    (by
      intro u v hadj huv
      apply hW hadj
      have hsub : coordinate u - coordinate v ∈ W :=
        (Submodule.Quotient.eq W).mp huv
      have hneg : ∀ z : ZMod 2, -z = z :=
        ZMod.neg_eq_self_mod_two
      have heq : edgeVector u v = coordinate u - coordinate v := by
        ext x
        simp [edgeVector, coordinate, Pi.single_apply, sub_eq_add_neg, hneg]
      rw [heq]
      exact hsub)

end GraphColor

/-- For every threshold `r`, an avoiding subspace of codimension at most `r`
exists exactly when the finite simple graph is colorable with `2^r` colors. -/
theorem solution (G : SimpleGraph V) (r : ℕ) :
    (∃ W : Submodule (ZMod 2) (V → ZMod 2),
      Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ W) ≤ r ∧ AvoidsEdges G W) ↔
      G.Colorable (2 ^ r) := by
  classical
  constructor
  · rintro ⟨W, hdim, hW⟩
    let Q := (V → ZMod 2) ⧸ W
    letI : Fintype Q := Fintype.ofFinite Q
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcardQ : Fintype.card Q = 2 ^ Module.finrank (ZMod 2) Q := by
      simpa using (Module.card_eq_pow_finrank (K := ZMod 2) (V := Q))
    have hcard : Fintype.card Q ≤ 2 ^ r := by
      rw [hcardQ]
      exact Nat.pow_le_pow_right (by norm_num) hdim
    let e : Q → Fin (2 ^ r) :=
      fun x => Fin.castLE hcard (Fintype.equivFin Q x)
    have he : Function.Injective e := by
      intro x y h
      apply (Fintype.equivFin Q).injective
      exact Fin.castLE_injective hcard h
    refine ⟨SimpleGraph.Coloring.mk (fun v => e (Submodule.Quotient.mk (coordinate v))) ?_⟩
    intro u v hadj huv
    apply (GraphColor.quotientColoring G W hW).valid hadj
    exact he huv
  · rintro ⟨C⟩
    let A := Fin r → ZMod 2
    have hcardA : Fintype.card A = 2 ^ r := by
      simp [A, ZMod.card]
    let enc : Fin (2 ^ r) → A :=
      (Fintype.equivFin A).symm ∘ Fin.cast hcardA.symm
    have henc : Function.Injective enc := by
      intro x y h
      apply Fin.cast_injective hcardA.symm
      exact (Fintype.equivFin A).symm.injective h
    let b := Pi.basisFun (ZMod 2) V
    let L : (V → ZMod 2) →ₗ[ZMod 2] A :=
      b.constr (ZMod 2) (fun v => enc (C v))
    let W := LinearMap.ker L
    refine ⟨W, ?_, ?_⟩
    · change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ LinearMap.ker L) ≤ r
      calc
        Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ LinearMap.ker L) =
            Module.finrank (ZMod 2) (LinearMap.range L) :=
          L.quotKerEquivRange.finrank_eq
        _ ≤ Module.finrank (ZMod 2) A := Submodule.finrank_le (LinearMap.range L)
        _ = r := by simp [A, Module.finrank_fintype_fun_eq_card]
    · intro u v hadj hmem
      have hzero : L (edgeVector u v) = 0 := LinearMap.mem_ker.mp hmem
      have hsum : enc (C u) + enc (C v) = 0 := by
        have hval : L (edgeVector u v) = enc (C u) + enc (C v) := by
          rw [edgeVector, map_add]
          simp [L, coordinate, b]
        rw [hval] at hzero
        exact hzero
      have heq : enc (C u) = enc (C v) := by
        have hneg : enc (C u) = -enc (C v) :=
          (add_eq_zero_iff_eq_neg).mp hsum
        ext i
        calc
          enc (C u) i = -(enc (C v) i) := congrFun hneg i
          _ = enc (C v) i := ZMod.neg_eq_self_mod_two _
      exact (C.valid hadj) (henc heq)

/-- Edgeless graphs have an avoiding subspace of codimension zero. -/
theorem edgeless_has_avoiding_subspace (G : SimpleGraph V) (hG : G = ⊥) :
    ∃ W : Submodule (ZMod 2) (V → ZMod 2),
      Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ W) = 0 ∧ AvoidsEdges G W := by
  have hcolor : G.Colorable 1 := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ : V => (0 : Fin 1)) ?_⟩
    intro u v hadj
    simp [hG] at hadj
  obtain ⟨W, hdim, hW⟩ := (solution G 0).2 (by simpa using hcolor)
  exact ⟨W, Nat.eq_zero_of_le_zero hdim, hW⟩

#print axioms solution
