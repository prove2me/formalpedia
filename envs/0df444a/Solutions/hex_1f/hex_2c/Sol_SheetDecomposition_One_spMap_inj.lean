-- Prove2me | solution 1 for SheetDecomposition.One.spMap_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:32.322851+00:00
-- url     : https://prove2.me/submissions/7624f862-7a1d-4992-a769-34f644b90ebd

import Definitions.hex_da.hex_fa.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifEx2
import Definitions.hex_5b.hex_1e.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceB
import Definitions.hex_50.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointGenericFibreStatement
import Definitions.hex_43.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericOfSmoothSurjectiveStatement
import Definitions.hex_d4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSurjectiveOpenImmersionStatement
import Definitions.hex_ad.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsResolutionGenericFibreStatement
import Definitions.hex_cc.hex_75.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePiece
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open SheetDecomposition.One
namespace SheetDecomposition.One
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S} (h : spMap f = spMap g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)
end SheetDecomposition.One
