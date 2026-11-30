-- Prove2me | solution 1 for GlobalTheory.KeyKa.topologicalKrullDim_le_of_finite_zeros
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:59:56.268868+00:00
-- url     : https://prove2.me/submissions/d9b0e740-1011-46c4-8255-6cebadb629ef

import Mathlib
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Theorems.hex_81.hex_74.Thm_GlobalTheory_DimCut_length_le
import Theorems.hex_64.hex_b3.Thm_GlobalTheory_DimCut_topologicalKrullDim_le
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_IsAmpleLB_isAffineOpen_nonzeroLocus
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_63.hex_7e.Thm_GlobalTheory_isAffineOpen_nonzeroLocus
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_nonzeroLocus_inf_chart
import Theorems.hex_60.hex_fd.Thm_GlobalTheory_nonzeroLocus_powSecMk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
namespace GlobalTheory.KeyKa
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] (x : KeyIn K) (n r : ℕ) (s : Fin r → RR x n) (W : Set x.P.A.left), 1 ≤ n → IsClosed W → W.Nonempty → {y ∈ W | ∀ i, y ∉ Out.nonzeroLocus (s i)}.Finite → topologicalKrullDim W ≤ r := by
  intro _ K _ x n r s W hn hW _ hf
  have := x.P.isAb.proper
  have hA := GlobalTheory.isAmpleLB_of_relAmple_of_isAffine x.P.A x.P.isLB x.P.ample
  refine GlobalTheory.DimCut.topologicalKrullDim_le hW
    (GlobalTheory.DimCut.length_le x.P.A.hom r (fun i => Out.nonzeroLocus (s i)) (fun i => ?_) (fun i y => ?_) W hW hf)
  · have h := hA.isAffineOpen_nonzeroLocus x.P.A.hom hn (GlobalTheory.powSecMk (L := x.P.L) n (s i).f fun a b =>
      ((s i).compat a b).trans (congrArg (· * _) (show ((x.P.L.g a b ^ (n : ℤ) : Γ(x.P.A.left, _)ˣ) :
        Γ(x.P.A.left, x.P.L.U a ⊓ x.P.L.U b)) = (x.P.L.g a b).val ^ n by simp)))
    exact (congrArg IsAffineOpen (GlobalTheory.nonzeroLocus_powSecMk (L := x.P.L) n (s i).f _)).mp h
  · obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (show y ∈ ⨆ k, x.P.L.U k by rw [x.P.isLB.cover]; trivial)
    exact ⟨_, (s i).f k, hk, GlobalTheory.nonzeroLocus_inf_chart (s i) k⟩
end GlobalTheory.KeyKa
