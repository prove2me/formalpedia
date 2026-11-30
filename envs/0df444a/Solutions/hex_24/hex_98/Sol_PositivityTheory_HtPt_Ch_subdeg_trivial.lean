-- Prove2me | solution 1 for PositivityTheory.HtPt.Ch.subdeg_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:59:33.075135+00:00
-- url     : https://prove2.me/submissions/aae288db-2c3e-4e1f-98a4-a788ff015d68

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_83.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquivStatement
import Definitions.hex_3c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeAdditiveSubQuotientStatement
import Definitions.hex_a4.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundleStatement
import Definitions.hex_15.hex_77.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNegStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Theorems.hex_d1.hex_d9.Thm_PositivityTheory_HtPt_Ch_basis_mem
import Theorems.hex_43.hex_12.Thm_PositivityTheory_HtPt_Ch_smul_mem_lat
import Theorems.hex_94.hex_04.Thm_PositivityTheory_HtPt_Ch_deg_triv
import Theorems.hex_d3.hex_24.Thm_PositivityTheory_HtPt_Ch_deg_mono
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isLatOf_latOf
import Theorems.hex_6d.hex_66.Thm_GlobalTheory_T_degree_additive_sub_quotient
import Theorems.hex_e7.hex_e4.Thm_GlobalTheory_T_sub_and_quotient_bundles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch
namespace PositivityTheory.HtPt.Ch
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ) (b : Module.Basis (Fin n) K V) (L : C.I → AddSubgroup V) (W : Submodule K V), (∀ i, IsLatOf C i b (L i)) → subDeg C L W ≤ 0 := by
  intro K _ C V _ _ _ n b L W h
  obtain ⟨hL, h0⟩ := deg_triv b h
  have hs := GlobalTheory.T.degree_additive_sub_quotient K C V L W hL
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K (fun q => W.mkQ (b q))
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have htop : ⊤ ≤ Submodule.span K (Set.range ((fun q => W.mkQ (b q)) ∘ a)) := by
    rw [hsp, show (Set.range fun q => W.mkQ (b q)) = W.mkQ '' Set.range b from
      Set.range_comp _ _, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_mkQ]
  let c := (Module.Basis.mk hli htop).reindex (Fintype.equivFin κ)
  have hc : ∀ q, c q = W.mkQ (b (a ((Fintype.equivFin κ).symm q))) := fun q => by simp [c]
  obtain ⟨hM, hM0⟩ := deg_triv (C := C) c (fun i => Inhab.isLatOf_latOf C i c)
  have := deg_mono K C _ _ _ hM (GlobalTheory.T.sub_and_quotient_bundles K C V L W hL).2 fun i y hy => by
    rw [← c.sum_repr y]
    refine sum_mem fun q _ => ⟨c.repr y q • b (a ((Fintype.equivFin κ).symm q)),
      smul_mem_lat (h i) (hy q) (basis_mem (h i) _), ?_⟩
    rw [hc]; simp
  omega
end PositivityTheory.HtPt.Ch
