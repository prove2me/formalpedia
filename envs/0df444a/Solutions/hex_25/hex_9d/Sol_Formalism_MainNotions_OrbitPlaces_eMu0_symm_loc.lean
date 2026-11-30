-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.eMu0_symm_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:59.593801+00:00
-- url     : https://prove2.me/submissions/ea8cddc1-d003-4093-94bd-ad85c5001183

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {Dx : DivX D} {T : TwForms D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (T : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl) (j : ℕ) (hj : j ≤ D.R.m)
    (z : ((T.fm u D.what₂.mu0).lat j).V) (hz : z ∈ locW D.what₂.places w ((T.fm u D.what₂.mu0).lat j).L) :
    (T.eMu0 u j hj).symm z ∈ locW D.what₂.places w ((D.fm u).lat j).L := by
  unfold locW at hz ⊢
  induction hz using Submodule.span_induction with
  | mem x hx =>
    exact Submodule.subset_span ((T.eMu0_lat u j hj _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hx))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subring.smul_def, map_smul]
    exact Submodule.smul_mem _ r hx
end Formalism.MainNotions.OrbitPlaces
