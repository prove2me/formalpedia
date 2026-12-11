-- Prove2me | Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfEtale
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfEtale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T05:32:06.480488+00:00
-- url     : https://prove2.me/theorems/d9868320-c62e-558d-a13e-e0d62ed454cd
-- title:
--   Generic Point In Open Of Etale
-- statement:
--   Definitions and structural lemmas for Generic Point In Open Of Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericPointInOpenOfEtale.lean

import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_2e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolOfFiniteSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
namespace GlobalTheory.GenFibre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
end GlobalTheory.GenFibre


