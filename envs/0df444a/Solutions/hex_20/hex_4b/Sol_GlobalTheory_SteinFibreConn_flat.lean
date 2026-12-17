-- Prove2me | solution 1 for GlobalTheory.SteinFibreConn.flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:43.984511+00:00
-- url     : https://prove2.me/submissions/48a2211c-5502-4b7b-abc9-f43d4e1bc486

import Mathlib
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_22.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfIsDomain
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreConnectedOfProper
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_c7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinFibreIsPreconnected
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_8c.hex_85.Thm_GlobalTheory_Conormal_map_eq_zero
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
set_option autoImplicit false
noncomputable section
open IsLocalRing CategoryTheory Limits
open GlobalTheory GlobalTheory.SteinFibreConn
variable {A : Type} [CommRing A] [IsDedekindDomain A] (v : HeightOneSpectrum A)
namespace GlobalTheory.SteinFibreConn
theorem _root_.solution : Module.Flat A (v.adicCompletionIntegers (FractionRing A)) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff x).1 hx
  have hc' : algebraMap A (v.adicCompletionIntegers (FractionRing A)) (c : A) * x = 0 := by
    rw [← Algebra.smul_def]; exact hc
  rcases mul_eq_zero.1 hc' with h | h
  · exfalso
    have h0 : (((algebraMap A (v.adicCompletionIntegers (FractionRing A)) (c : A)) :
        v.adicCompletionIntegers (FractionRing A)) : v.adicCompletion (FractionRing A)) = 0 := by
      rw [h]; rfl
    have h1 : algebraMap (FractionRing A) (v.adicCompletion (FractionRing A))
        (algebraMap A (FractionRing A) (c : A)) = 0 := h0
    rw [map_eq_zero, IsFractionRing.to_map_eq_zero_iff] at h1
    exact nonZeroDivisors.coe_ne_zero c h1
  · exact (Submodule.mem_bot _).2 h
end GlobalTheory.SteinFibreConn
