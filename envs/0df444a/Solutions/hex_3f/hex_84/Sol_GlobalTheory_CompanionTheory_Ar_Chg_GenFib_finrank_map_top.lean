-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Chg.GenFib.finrank_map_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:54.143133+00:00
-- url     : https://prove2.me/submissions/441fa01d-2899-4155-8556-6f03cae1b615

import Mathlib
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_2c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowOfMemCellSec
import Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.GenFib
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
variable {K₀ : Type} {J₀ : K₀ → Type} {K : Type} {J : K → Type} {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]
  [CharZero Ω₀] [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.Chg.GenFib
theorem _root_.solution (i : Ω₀ →+* Ω) :
    Module.finrank ((⊤ : IntermediateField ℚ Ω₀).map i.toRatAlgHom) Ω =
      (letI := i.toAlgebra; Module.finrank Ω₀ Ω) := by
  letI := i.toAlgebra
  rw [← AlgHom.fieldRange_eq_map]
  let e := AlgEquiv.ofInjectiveField i.toRatAlgHom
  symm
  refine Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl Ω) ?_
  ext a
  rfl
end GlobalTheory.CompanionTheory.Ar.Chg.GenFib
