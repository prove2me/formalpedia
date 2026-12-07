-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.GluingInclusion.chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:43:30.49852+00:00
-- url     : https://prove2.me/submissions/4af8d5ae-b468-4d33-b0dd-57fe3f82a5df

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_2c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterExistsUniqueStatement
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_14.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_AdmissibleTransport
import Theorems.hex_12.hex_6b.Thm_PositivityTheory_Rg_BcB_F_Eig_GluingInclusion_wexp_lt
import Theorems.hex_c5.hex_41.Thm_PositivityTheory_Rg_BcB_F_Eig_GluingInclusion_tdiag_val
import Theorems.hex_88.hex_c1.Thm_GlobalTheory_BorelUMod_zpow_finset_sum
import Theorems.hex_e6.hex_d0.Thm_GlobalTheory_CompanionTheory_KUFactsU_ordL_zpow
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
theorem _root_.solution {n : ℕ} {w : Pl E} {ϖ : (w.adicCompletion E)ˣ}
    (hv : Valued.v (ϖ : w.adicCompletion E) =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {q : ℕ} (hq : q ≠ 0) (β : Fin (n / 2) → ℂˣ) (l : Fin (n / 2) → ℤ) (t : GU (cj w) n)
    (ht : (t : GLw n w) = tdiag ϖ (wexp n l)) :
    chiDeltaU q (fun i => (β i : ℂ)) t =
      pw β l * (q : ℂ) ^ (-∑ i : Fin (n / 2), ((n : ℤ) - 1 - 2 * (i : ℕ)) * l i) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hent : ∀ (i : Fin (n / 2)) (h : (i : ℕ) < n),
      ordL (((t : GL (Fin n) (w.adicCompletion E)) : Matrix (Fin n) (Fin n) (w.adicCompletion E)) ⟨i, h⟩ ⟨i, h⟩) =
        l i := by
    intro i h
    rw [ht, tdiag_val, Matrix.diagonal_apply_eq, GlobalTheory.CompanionTheory.KUFactsU.ordL_zpow hv, wexp_lt]
  unfold chiDeltaU pw
  rw [Finset.prod_congr rfl fun i _ => by rw [dif_pos (show (i : ℕ) < n by have := i.2; omega), hent],
    Finset.prod_mul_distrib, ← GlobalTheory.BorelUMod.zpow_finset_sum hq0]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [Units.val_zpow_eq_zpow_val]
  · congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
end PositivityTheory.Rg.BcB.F.Eig.GluingInclusion
