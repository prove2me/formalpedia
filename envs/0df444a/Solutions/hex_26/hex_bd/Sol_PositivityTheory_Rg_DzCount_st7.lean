-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.st7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:26:07.67998+00:00
-- url     : https://prove2.me/submissions/4a551109-cefb-4bac-b031-552c2a79c1d9

import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_7d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleTransportRep
import Definitions.hex_84.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCuspidalWithLabelStatement
import Definitions.hex_f6.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalLabelUniqueStatement
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_5c.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_FiniteCuspidalOfIsCuspidal
import Theorems.hex_41.hex_c9.Thm_PositivityTheory_Rg_DzCount_finite_cuspidal_of_isCuspidal
import Theorems.hex_cd.hex_15.Thm_PositivityTheory_Rg_DzCount_hasCuspLabel_of_equiv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a0.hex_3f.Thm_GlobalTheory_SerOSys_ZSum_isIrreducible_of_simple
import Theorems.hex_d0.hex_53.Thm_GlobalTheory_T_cuspidal_label_unique
import Theorems.hex_ff.hex_74.Thm_GlobalTheory_T_exists_cuspidal_with_label
import Theorems.hex_60.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CuspExists_exists_monic_irreducible_4b6ba284380d
import Theorems.hex_74.hex_c1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CuspExists_nonempty_labelConv_884a4e1c2567


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
namespace PositivityTheory.Rg.DzCount
theorem _root_.solution : St7 := by
  intro K _ _ n hn
  classical
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨C⟩ := GlobalTheory.CompanionTheory.Hypotheses₂.CuspExists.nonempty_labelConv K
  obtain ⟨P0, a0, b0, c0, d0⟩ := GlobalTheory.CompanionTheory.Hypotheses₂.CuspExists.exists_monic_irreducible K n hn
  obtain ⟨τ0, -⟩ := GlobalTheory.T.exists_cuspidal_with_label K C n hn P0 a0 b0 c0 d0
  have hex : ∀ P : K[X], ∃ τ : FDRep ℂ (GL (Fin n) K), P ∈ Lab K n →
      CategoryTheory.Simple τ ∧ Formalism.IrreducibleCountingLemmas.TYPES.IsCuspidal K τ ∧ Formalism.IrreducibleCountingLemmas.TYPES.HasCuspLabel C τ P := by
    intro P
    by_cases hP : P ∈ Lab K n
    · obtain ⟨p1, p2, p3, p4⟩ := hP
      obtain ⟨τ, hs, hc, hl⟩ := GlobalTheory.T.exists_cuspidal_with_label K C n hn P p1 p2 p3 p4
      exact ⟨τ, fun _ => ⟨hs, hc, hl⟩⟩
    · exact ⟨τ0, fun h' => absurd h' hP⟩
  choose τ hτ using hex
  refine ⟨τ, fun P hP => ⟨GlobalTheory.SerOSys.ZSum.isIrreducible_of_simple _ (hτ P hP).1,
    finite_cuspidal_of_isCuspidal _ (hτ P hP).2.1⟩, ?_⟩
  rintro P hP P' hP' ⟨e, he⟩
  exact GlobalTheory.T.cuspidal_label_unique K C (Fin n) (τ P') P P' (hasCuspLabel_of_equiv C e he (hτ P hP).2.2)
    (hτ P' hP').2.2
end PositivityTheory.Rg.DzCount
