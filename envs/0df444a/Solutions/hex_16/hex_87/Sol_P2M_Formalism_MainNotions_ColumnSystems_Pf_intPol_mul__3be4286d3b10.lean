-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_mul__3be4286d3b10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:22:29.583715+00:00
-- url     : https://prove2.me/submissions/1be9ab84-1ee3-4e09-b460-f07abf9bf5f1

import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol

set_option autoImplicit false

open Formalism.MainNotions.G

theorem solution {O : Type} [CommRing O] [IsDomain O]
    {σ : Type} {x y : MvPolynomial σ (KK O)}
    (hx : x ∈ IntPol O σ) (hy : y ∈ IntPol O σ) :
    x * y ∈ IntPol O σ := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, (MvPolynomial.mapAlgHom (Algebra.ofId O (KK O))).map_mul a b⟩
