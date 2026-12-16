-- Prove2me | solution 1 for GlobalTheory.ProjHol.exists_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:47:02.466576+00:00
-- url     : https://prove2.me/submissions/1dfb8576-d922-4617-bf78-8051700391dc

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapTangentDifferential
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingStalk
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapToProjectiveSpace
import Theorems.hex_d8.hex_89.Thm_GlobalTheory_ProjHol_exists_quotient
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_90.hex_df.Thm_GlobalTheory_AffineCover_exists_quotient
import Theorems.hex_10.hex_e8.Thm_GlobalTheory_AffineQuotient_exists_quotient
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_b6.hex_46.Thm_GlobalTheory_SepPoints_exists_quotient
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ef.hex_43.Thm_GlobalTheory_TorusQuotientGlue_exists_quotient
import Theorems.hex_cf.hex_71.Thm_GlobalTheory_TorusQuotientLift_exists_quotient
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Polynomial
open GlobalTheory.WeierstrassCurve (affineX affineY)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
open GroundTheory.Global.Elliptic
variable (Λ : PeriodPair) {Ω : ℂ} (W : WeierstrassCurve ℂ)
namespace GlobalTheory.ProjHol
theorem _root_.solution (hΩ : Ω ≠ 0) {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} (hf : ∀ j, IsEllipticFunction Λ (f j)) :
    ∃ v : ι → W.toAffine.CoordinateRing, ∀ᶠ z in codiscrete ℂ, ∀ e, IsEvalAt Λ W Ω z e →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ j, e (v j) = c * f j z := by
  classical
  choose a d h using fun j => exists_quotient Λ W hΩ (hf j)
  refine ⟨fun j => a j * ∏ i ∈ Finset.univ.erase j, d i, ?_⟩
  filter_upwards [eventually_all.2 h] with z hz e he
  refine ⟨∏ i, e (d i), Finset.prod_ne_zero_iff.2 fun i _ => (hz i e he).1, fun j => ?_⟩
  rw [map_mul, map_prod, (hz j e he).2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  ring
end GlobalTheory.ProjHol
