-- Prove2me | solution 1 for GlobalTheory.SplitKernel.kills_of_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:13.042019+00:00
-- url     : https://prove2.me/submissions/2b803ce3-2650-491c-b9dc-860e7df1c07f

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_SplitKernel_span_X_le_span_act
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.SplitKernel
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
theorem solution [IsLocalRing V] (B : FB V d O) (N M : ℕ) (hN : IsUnit (N : V)) {S : Type} [CommRing S]
    [Algebra V S] (χ : PS V 1 d →ₐ[V] S) (h : ∀ i, χ (B.A.act ((N * M : ℕ) : O) i) = 0) (i : Fin d) :
    χ (B.A.act (M : O) i) = 0 := by
  have hs : HasSubst (fun p : Fin 1 × Fin d => (![B.A.act (M : O)] : Fin 1 → Pt V 1 d) p.1 p.2) :=
    hasSubst_of_constantCoeff_zero fun p => by simp [B.A.const]
  have hk : Ideal.span (Set.range (B.A.act (N : O))) ≤ RingHom.ker (χ.comp (substAlgHom hs)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := h j
    rw [Nat.cast_mul, B.A.mul_act] at this
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, substAlgHom_apply]
    exact this
  have := hk (span_X_le_span_act B N hN (Ideal.subset_span ⟨(0, i), rfl⟩))
  rwa [RingHom.mem_ker, AlgHom.comp_apply, substAlgHom_X] at this
