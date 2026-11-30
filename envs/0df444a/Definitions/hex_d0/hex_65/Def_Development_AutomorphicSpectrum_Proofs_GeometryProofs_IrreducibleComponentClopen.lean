-- Prove2me | Definitions.hex_d0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleComponentClopen
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleComponentClopen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:04.646685+00:00
-- url     : https://prove2.me/theorems/d06530bb-62c5-552c-9d10-09a2b18be51c
-- title:
--   Irreducible Component Clopen
-- statement:
--   Definitions and structural lemmas for Irreducible Component Clopen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IrreducibleComponentClopen.lean

import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsClopenIrreducibleCpt
import Definitions.hex_4f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentOpenStalksDomain
import Definitions.hex_9a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonemptyCptOverOfFlatPreimmersion
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Br
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
end GlobalTheory.CompanionTheory.Ar.Br


