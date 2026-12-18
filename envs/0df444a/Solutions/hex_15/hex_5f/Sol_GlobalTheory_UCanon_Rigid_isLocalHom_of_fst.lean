-- Prove2me | solution 1 for GlobalTheory.UCanon.Rigid.isLocalHom_of_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:31:39.622547+00:00
-- url     : https://prove2.me/submissions/8db6c59e-49e7-4c91-a06f-13e97749a2a0

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_77.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffPow
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseRigidityTangentVectorConstantStatement
import Definitions.hex_68.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRigiditySndEqZeroCanonicalChartStatement
import Definitions.hex_48.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalDataRigidAlongStratum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.Rigid
namespace GlobalTheory.UCanon.Rigid
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {k : Type} [Field k] (θ : R →+* DualNumber k)
    (h : ∀ r ∈ maximalIdeal R, (θ r).fst = 0) : IsLocalHom θ := by
  refine ⟨fun r hr => ?_⟩
  by_contra hn
  have hm : r ∈ maximalIdeal R := (mem_maximalIdeal r).mpr hn
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, h r hm] at hr
  exact not_isUnit_zero hr
end GlobalTheory.UCanon.Rigid
