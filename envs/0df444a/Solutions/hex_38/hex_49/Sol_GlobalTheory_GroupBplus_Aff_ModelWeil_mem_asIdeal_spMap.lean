-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.ModelWeil.mem_asIdeal_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:56:24.555302+00:00
-- url     : https://prove2.me/submissions/d6b75f43-887f-4e82-be98-6ab0db74ab6b

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_8c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalWeilPairingEq
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_bd.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubWeilEqTransport
import Definitions.hex_0f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCubWeilTorsMap
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisibleExtensionTate
import Theorems.hex_ff.hex_a5.Thm_GlobalTheory_GroupBplus_Aff_ModelWeil_spMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.ModelWeil
namespace GlobalTheory.GroupBplus.Aff.ModelWeil
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : Sp B) (a : A) :
    a ∈ PrimeSpectrum.asIdeal (spMap f x) ↔ f a ∈ PrimeSpectrum.asIdeal x := by
  rw [spMap_apply]; rfl
end GlobalTheory.GroupBplus.Aff.ModelWeil
