-- Prove2me | solution 1 for NielsenSemitaLogic.propertyT_forces_contraction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:50:20.358409+00:00
-- url     : https://prove2.me/submissions/2a427015-0a65-4872-8cb5-d267d87dc7aa

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
import Definitions.hex_04.hex_d8.Def_NS_Charge
import Definitions.hex_f8.hex_6c.Def_NS_IsometricRep
open NielsenSemitaLogic
theorem solution {X : Type} {L : LevinCover X}
    {E : SATEncoding L} {C : CompactClosure E}
    {H : HopfCharge E} {S : ContractionSpectrum E H}
    {G : Type} [Group G]
    (hT : HasPropertyT G) (conn : SpectralConnection S G)
    (h_no_inv : ∀ x (hxF : x ∈ C.F) (hne : ∀ φ : X, E.encode φ ≠ x),
      ∀ w : conn.HilbertSpace, IsInvariant (conn.boundary_rep x hxF hne) w → w = 0) :
    ∀ x ∈ C.F, (∀ φ : X, E.encode φ ≠ x) → S.eigMod x < 1 := by
  intro x hxF hne
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨ε, hε, h⟩ := hT
  obtain ⟨v, hv, hv2⟩ := conn.unit_eigenvalue_gives_almost_invariant x hxF hne hlt ε hε
  obtain ⟨w, hw, hinv⟩ := h conn.HilbertSpace (conn.boundary_rep x hxF hne) ⟨v, hv, hv2⟩
  exact hw (h_no_inv x hxF hne w hinv)
