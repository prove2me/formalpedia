-- Prove2me | Definitions.hex_b9.hex_34.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsBialgHom
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsBialgHom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:32:56.878557+00:00
-- url     : https://prove2.me/theorems/b934e2df-5e62-4502-b049-ae84f04de1d9
-- title:
--   Exists Bialg Hom
-- statement:
--   Definitions and structural lemmas for Exists Bialg Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsBialgHom.lean

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace PositivityTheory.HtPt.Twpol
open Coalgebra WithConv
section Level
variable {O A : Type} [CommRing O] [CommRing A] [Bialgebra O A] [Module.Finite O A] [Module.Projective O A]
  {J : Type} (x : J → A →ₐ[O] O)
abbrev fm (a : J) : CartierDual O A := toConv (x a).toLinearMap
end Level
end PositivityTheory.HtPt.Twpol


