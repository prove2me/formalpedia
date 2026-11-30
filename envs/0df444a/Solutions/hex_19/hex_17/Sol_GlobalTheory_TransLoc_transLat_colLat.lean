-- Prove2me | solution 1 for GlobalTheory.TransLoc.transLat_colLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:44:10.635152+00:00
-- url     : https://prove2.me/submissions/f7a9562c-f00e-45aa-a2e9-cb7b524bfb0f

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_39.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NabIndepAndDelIndepLocalConditionsStatement
import Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_TransLoc_mem_of_forall_locP
import Theorems.hex_76.hex_d5.Thm_GlobalTheory_TransLoc_mem_map_actP
import Theorems.hex_64.hex_48.Thm_GlobalTheory_TransLoc_mem_transLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.TransLoc
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.TransLoc
theorem _root_.solution (lam : ι → DomWeight n) (T : Submodule (𝓞 K) (Pol K ι n)) (B : ι → GL (Fin n) K)
    (hI : ∀ (w : HeightOneSpectrum (𝓞 K)) (B' : ι → GL (Fin n) K), (∀ τ, IsBasisAt w (colLat (B τ)) (B' τ)) →
      ∀ F : Pol K ι n, actP lam B⁻¹ F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T → actP lam B'⁻¹ F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T) :
    transLat lam T (fun τ => colLat (B τ)) = T.map ((actP lam B).restrictScalars (𝓞 K)) := by
  ext F
  rw [mem_map_actP, mem_transLat]
  constructor
  · intro h
    exact mem_of_forall_locP T fun w => h w B fun _ => rfl
  · intro h w B' hB'
    exact hI w B' hB' F ⟨1, Submonoid.one_mem _, by rw [one_smul]; exact h⟩
end GlobalTheory.TransLoc
