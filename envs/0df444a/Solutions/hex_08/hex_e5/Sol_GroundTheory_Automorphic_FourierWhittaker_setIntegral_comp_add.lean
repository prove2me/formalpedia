-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:07:45.46074+00:00
-- url     : https://prove2.me/submissions/34bf43c6-67ad-453b-87e9-3deb649e0d48

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Theorems.hex_67.hex_d2.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_image_add
import Theorems.hex_dd.hex_b1.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_vecDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (a : ι → 𝔸[K]) {h : (ι → 𝔸[K]) → ℂ}
    (hh : ∀ ξ ∈ vecLattice K ι, ∀ x, h (ξ + x) = h x) :
    ∫ x in vecDomain K ι, h (x + a) ∂vecMeasure K ι = ∫ x in vecDomain K ι, h x ∂vecMeasure K ι := by
  have hmp : MeasurePreserving (· + a) (vecMeasure K ι) (vecMeasure K ι) :=
    measurePreserving_add_right _ a
  have hme : MeasurableEmbedding (· + a : (ι → 𝔸[K]) → ι → 𝔸[K]) :=
    (Homeomorph.addRight a).measurableEmbedding
  rw [← hmp.setIntegral_image_emb hme h]
  exact (isAddFundamentalDomain_image_add a).setIntegral_eq isAddFundamentalDomain_vecDomain
    fun g x => hh g g.2 x
end GroundTheory.Automorphic.FourierWhittaker
