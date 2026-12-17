-- Prove2me | solution 1 for GlobalTheory.HTLine.epi_spMap_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:10:19.905886+00:00
-- url     : https://prove2.me/submissions/5bf93831-3587-4c14-aea6-cb49b68b494f

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsOfGenericLevel
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HTLine
theorem _root_.solution (Ω L : Type) [Field Ω] [Field L] (iL : Ω →+* L) : Epi (spMap iL) := by
  letI : Algebra Ω L := iL.toAlgebra
  have hf : Flat (spMap iL) := by
    rw [show spMap iL = Spec.map (CommRingCat.ofHom iL) from rfl]
    rw [Flat.SpecMap_iff]
    exact (RingHom.flat_algebraMap_iff).2 inferInstance
  have hs : Surjective (spMap iL) := ⟨fun z =>
    ⟨(default : PrimeSpectrum L), Subsingleton.elim (α := PrimeSpectrum Ω) _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _
end GlobalTheory.HTLine
