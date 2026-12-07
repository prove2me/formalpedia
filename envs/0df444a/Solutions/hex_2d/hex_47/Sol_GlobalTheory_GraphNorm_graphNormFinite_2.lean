-- Prove2me | solution 2 for GlobalTheory.GraphNorm.graphNormFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:26.747612+00:00
-- url     : https://prove2.me/submissions/c91276f1-0a88-4858-8ad9-600264553ac2

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaSplitPlaceStatement
import Definitions.hex_6c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaInertPlaceStatement
import Definitions.hex_27.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersectionStatement
import Definitions.hex_62.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetInertPlaceLatticeLengthStatement
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryLocalPointLatticeGraphNormIdentity
import Theorems.hex_46.hex_53.Thm_GlobalTheory_GraphNorm_unitaryLocalPoint_latticeGraphNorm_identity
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_aa.hex_70.Thm_Formalism_UG_Final_CartanDecomp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_T_doublingNorm_det_inertPlace_lattice_length
import Theorems.hex_e4.hex_75.Thm_GlobalTheory_T_doublingNorm_det_splitPlace_lattice_intersection
import Theorems.hex_a5.hex_c7.Thm_GlobalTheory_T_graph_element_iwasawa_inert_place
import Theorems.hex_41.hex_a4.Thm_GlobalTheory_T_graph_element_iwasawa_split_place
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
namespace GlobalTheory.GraphNorm
private theorem exists_isElemDiv {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (x : GL (Fin n) (Fv F v)) : ∃ d : Fin n → (Fv F v)ˣ, IsElemDiv x d := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hv : Valued.v ((π : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hπ
  have hϖ0 : ((π : F) : v.adicCompletion F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have hmem : ((π : F) : v.adicCompletion F) ∈ Formalism.UG.Ov F v := by
    show _ ∈ v.adicCompletionIntegers F
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hv, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by norm_num)
  obtain ⟨a, -, k₁, hk₁, k₂, hk₂, hx⟩ := Formalism.UG.Final.CartanDecomp F v n _ hmem hv x
  refine ⟨fun i => Units.mk0 (((π : F) : v.adicCompletion F) ^ (a i)) (zpow_ne_zero _ hϖ0), k₁, hk₁, k₂, hk₂, ?_⟩
  rw [hx]
  rfl
private theorem min_self_inv_le_one (a : ℝ≥0) : min a a⁻¹ ≤ 1 := by
  rcases le_total a 1 with h1 | h1
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h1)
private theorem natCast_zpow_neg_le_one (N l : ℕ) (hN : 1 ≤ N) : ((N : ℝ≥0)) ^ (-(l : ℤ)) ≤ 1 := by
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN))
end GlobalTheory.GraphNorm
end
end

set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
open GlobalTheory GlobalTheory.GraphNorm
namespace GlobalTheory.GraphNorm
theorem _root_.solution : GraphNormFinite := by
  intro F E _ _ _ _ _ σ h n J hJ L _ v hSD
  refine ⟨?_, ?_⟩
  · intro τ β hβ g
    obtain ⟨p, k, hk, hpk⟩ := GlobalTheory.T.graph_element_iwasawa_split_place F E σ h n J hJ L v hSD ⟨τ⟩ g
    have hlat := unitaryLocalPoint_latticeGraphNorm_identity F E σ h n J hJ L v g p k hk hpk
    have hgr : graphHgt σ J L v g = absEv F E v (Matrix.GeneralLinearGroup.det
        (leviOf finSumFinEquiv (matHom (Fv F v) σ (dblGram finSumFinEquiv J)) p)) := by
      rw [graphHgt, hpk, hgtFin_mul p hk]
      rfl
    refine ⟨exists_isElemDiv _, ?_, ?_⟩
    · intro d hd
      rw [hgr]
      exact GlobalTheory.T.doublingNorm_det_splitPlace_lattice_intersection F E σ h n J hJ L v hSD τ β hβ g _ hlat d hd
    · obtain ⟨d, hd⟩ := exists_isElemDiv (splitEquivIn h hJ τ β g)
      rw [hgr, GlobalTheory.T.doublingNorm_det_splitPlace_lattice_intersection F E σ h n J hJ L v hSD τ β hβ g _ hlat d hd]
      exact Finset.prod_le_one (fun _ _ => by positivity) (fun i _ => min_self_inv_le_one _)
  · intro P hP g
    obtain ⟨p, k, hk, hpk⟩ := GlobalTheory.T.graph_element_iwasawa_inert_place F E σ h n J hJ L v hSD P hP g
    have hlat := unitaryLocalPoint_latticeGraphNorm_identity F E σ h n J hJ L v g p k hk hpk
    have hgr : graphHgt σ J L v g = absEv F E v (Matrix.GeneralLinearGroup.det
        (leviOf finSumFinEquiv (matHom (Fv F v) σ (dblGram finSumFinEquiv J)) p)) := by
      rw [graphHgt, hpk, hgtFin_mul p hk]
      rfl
    obtain ⟨l, hl1, hl2⟩ := GlobalTheory.T.doublingNorm_det_inertPlace_lattice_length F E σ h n J hJ L v P hP g _ hlat
    refine ⟨⟨l, hl1, hgr.trans hl2⟩, ?_⟩
    rw [hgr, hl2]
    apply natCast_zpow_neg_le_one
    exact Nat.one_le_iff_ne_zero.mpr (fun h0 => P.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0))
end GlobalTheory.GraphNorm
