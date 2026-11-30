-- Prove2me | solution 1 for Scott1980.Neighborhood.consFold_decidable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:09.247519+00:00
-- url     : https://prove2.me/submissions/1fb35bd2-4d21-4756-8775-e974bb2aa0cd

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_a2.hex_08.Thm_Scott1980_Neighborhood_consCharAt_spec
import Theorems.hex_b2.hex_c8.Thm_Scott1980_Neighborhood_primrec_consCharAt
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
namespace Scott1980.Neighborhood
theorem _root_.solution (projFn fc : ℕ → ℕ)
    (hfc : ∀ s, fc s = 1 ↔ ∃ k, P.X k ⊆ P.X s.unpair.1 ∩ P.X s.unpair.2)
    (hprojp : Nat.Primrec projFn) (hfcp : Nat.Primrec fc) :
    RecDecidable (fun w =>
      V.mem (interFrom P V.master
        (List.map projFn (bitSelect (decodeList w.unpair.2) w.unpair.1)))) :=
  ⟨consCharAt P projFn fc, primrec_consCharAt P hprojp hfcp,
    fun w => (consCharAt_spec P projFn fc hfc w).symm⟩
end Scott1980.Neighborhood
