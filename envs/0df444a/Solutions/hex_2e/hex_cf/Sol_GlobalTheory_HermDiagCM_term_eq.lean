-- Prove2me | solution 1 for GlobalTheory.HermDiagCM.term_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:23:20.299503+00:00
-- url     : https://prove2.me/submissions/63442101-97be-4a39-8453-8a8a95198c08

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeSpansRealSpace
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c7.hex_c2.Thm_GlobalTheory_RapidFourier_term_eq
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermDiagCM
open ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (σ : E →+* ℂ) (β x x' : E) (hβ : conj (σ β) = -σ β) :
    (2 * Complex.I * σ β) * (((σ x * conj (σ x')).im : ℝ) : ℂ) =
      σ (β * x * IsCMField.complexConj E x') + conj (σ (β * x * IsCMField.complexConj E x')) := by
  have hz : σ x * conj (σ x') - conj (σ x) * σ x' =
      (2 * ((σ x * conj (σ x')).im : ℝ) : ℂ) * Complex.I := by
    have h0 := Complex.sub_conj (σ x * conj (σ x'))
    rw [map_mul, Complex.conj_conj] at h0
    rw [h0]
    push_cast
    ring
  simp only [map_mul, IsCMField.complexEmbedding_complexConj, hβ]
  rw [Complex.conj_conj]
  push_cast at hz
  linear_combination (-σ β) * hz
