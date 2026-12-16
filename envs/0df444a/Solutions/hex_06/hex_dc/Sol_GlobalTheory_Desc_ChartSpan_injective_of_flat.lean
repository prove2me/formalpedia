-- Prove2me | solution 1 for GlobalTheory.Desc.ChartSpan.injective_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:33:19.186658+00:00
-- url     : https://prove2.me/submissions/851f0168-3962-4b4d-9ca5-8a61cddb5e2b

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Definitions.hex_0e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimesStatement
import Definitions.hex_ed.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrimeStatement
import Definitions.hex_e5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjointStatement
import Definitions.hex_2d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomCoeffSpanSetSectionsFlatBaseChangeNormalStatement
import Definitions.hex_50.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCartierMultipleChartIffRegularCodimOneStatement
import Definitions.hex_70.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierMultipleGlobalSectionsChartEqSpan
import Theorems.hex_22.hex_79.Thm_GlobalTheory_Desc_GaussPt_injective_of_flat
import Theorems.hex_58.hex_56.Thm_GlobalTheory_FamilyModel_injective_of_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.ChartSpan
theorem solution {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [Nontrivial S] (ρ : R →+* S)
    (h : ρ.Flat) : Function.Injective ρ := by
  letI := ρ.toAlgebra
  haveI : Module.Flat R S := h
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hne
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := S) (isRegular_of_ne_zero hne)
  have h10 : r • (1 : S) = r • (0 : S) := by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hr, smul_zero, zero_mul]
  exact one_ne_zero (hreg h10)
