-- Prove2me | Definitions.hex_70.hex_ed.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMuLink
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushMuLink
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:10.759857+00:00
-- url     : https://prove2.me/theorems/70eda1bb-a4a2-5e0b-9835-4205adb85b5a
-- title:
--   Deg Push Mu Link
-- statement:
--   Definitions and structural lemmas for Deg Push Mu Link, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushMuLink.lean

import Definitions.hex_d4.hex_2d.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMuLinkA
import Definitions.hex_69.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeFlagTensorStatement
import Definitions.hex_09.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDatumDegreeSumStatement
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
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
def muRev (p q : ℕ) (m : Fin q) : Fin (p + q) := ⟨p + q - 1 - m, by have := m.2; omega⟩
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S' : Finset ℕ} {Ω' : Type} [Field Ω'] {K' : Type} [Fintype K']
  {J' : K' → Type} [∀ k, Fintype (J' k)] {y' : (Σ k, J' k) → Ω'} {𝔐' : HodgeCpt Y S' y'} (Fl : 𝔐'.Flag)
end
end SheetDecomposition


