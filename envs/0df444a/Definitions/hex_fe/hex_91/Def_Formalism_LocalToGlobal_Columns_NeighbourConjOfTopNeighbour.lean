-- Prove2me | Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
-- name    : Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:09:33.371696+00:00
-- url     : https://prove2.me/theorems/fe91574e-bd53-540e-b40f-ec1759d723b9
-- title:
--   Neighbour Conj Of Top Neighbour
-- statement:
--   Definitions and structural lemmas for Neighbour Conj Of Top Neighbour, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NeighbourConjOfTopNeighbour.lean

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section ConjLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end ConjLat
section ConjDeco
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
open Classical in

def decoratedNeighbourAtPrime (Q : HeightOneSpectrum (𝓞 E)) (g : DecoSet E n ST SG) : DecoSet E n ST SG :=
  if h : (g.heckeSet Q.asIdeal n).Nonempty then h.some else g
variable (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P)
  (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
include hne hST hSG
end ConjDeco
end Formalism.L2.Col


