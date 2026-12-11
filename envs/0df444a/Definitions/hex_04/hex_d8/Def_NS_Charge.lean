-- Prove2me | Definitions.hex_04.hex_d8.Def_NS_Charge
-- name    : NS_Charge
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:05:06.735713+00:00
-- url     : https://prove2.me/theorems/04d81cd6-29a7-5691-ab1e-7aa9eb294439
-- title:
--   Nielsen–Semita: Charge
-- statement:
--   The Hopf charge-sector interface compatible with the open stages, the assertion that every boundary point has finite charge, and the contraction spectrum coupling $\mathrm{eigMod}\,x<1-1/(q+1)$ to charge $q$. The spectral connection produces globally almost-invariant vectors whenever $\mathrm{eigMod}\,x\ge1$ at a boundary point.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L573-L647

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
import Definitions.hex_f8.hex_6c.Def_NS_IsometricRep

namespace NielsenSemitaLogic
structure HopfCharge {X : Type} {L : LevinCover X} (E : SATEncoding L) where
  hasCharge : E.Space → ℕ → Prop
  charge_in_stage : ∀ (x : E.Space) (q : ℕ), hasCharge x q → x ∈ E.openStage q

def AllBoundaryCharged {X : Type} {L : LevinCover X}
    (E : SATEncoding L) (C : CompactClosure E) (H : HopfCharge E) : Prop :=
  ∀ x ∈ C.F, (∀ φ : X, E.encode φ ≠ x) → ∃ q : ℕ, H.hasCharge x q

structure ContractionSpectrum {X : Type} {L : LevinCover X}
    (E : SATEncoding L) (H : HopfCharge E) where
  eigMod : E.Space → ℝ
  contraction_gives_charge :
    ∀ (x : E.Space) (q : ℕ), eigMod x < 1 - 1 / ((q : ℝ) + 1) → H.hasCharge x q

structure SpectralConnection {X : Type} {L : LevinCover X}
    {E : SATEncoding L} {C : CompactClosure E}
    {H : HopfCharge E} (S : ContractionSpectrum E H)
    (G : Type) [Group G] where
  HilbertSpace : Type
  [nacg : NormedAddCommGroup HilbertSpace]
  [ns : NormedSpace ℝ HilbertSpace]
  boundary_rep : ∀ x, x ∈ C.F → (∀ φ : X, E.encode φ ≠ x) →
    IsometricRep G HilbertSpace
  unit_eigenvalue_gives_almost_invariant :
    ∀ x (hxF : x ∈ C.F) (hne : ∀ φ : X, E.encode φ ≠ x),
      1 ≤ S.eigMod x →
        ∀ (ε : ℝ), 0 < ε →
          ∃ v : HilbertSpace, v ≠ 0 ∧
            ∀ g : G, ‖(boundary_rep x hxF hne).act g v - v‖ < ε * ‖v‖

attribute [instance] SpectralConnection.nacg SpectralConnection.ns
end NielsenSemitaLogic


