-- Prove2me | solution 1 for GlobalTheory.SW.lag_graph_or_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:59.680732+00:00
-- url     : https://prove2.me/submissions/e1e1b3cd-5845-4a3f-9494-a7386677a7bd

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_42.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledIsotropicStructureGeneral
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MaximalIsotropicDoubledGraphOrIsotropic
import Theorems.hex_34.hex_1c.Thm_GlobalTheory_SW_DblLag_iso_of_mem
import Theorems.hex_cf.hex_ac.Thm_GlobalTheory_SW_DblLag_finrank_botSpan
import Theorems.hex_1e.hex_1a.Thm_GlobalTheory_SW_DblLag_pair_dblT
import Theorems.hex_46.hex_ee.Thm_GlobalTheory_SW_DblLag_mem_iota
import Theorems.hex_43.hex_62.Thm_GlobalTheory_SW_DblLag_coord_apply
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_DoubledSpace_reducedForm_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_86.hex_5f.Thm_GlobalTheory_SW_DblPair_kappa_ne
import Theorems.hex_bf.hex_bf.Thm_GlobalTheory_doubled_isotropic_structure
import Theorems.hex_17.hex_92.Thm_GlobalTheory_isoTransvection_injective
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.DoubledSpace.reducedForm_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory.SW.DblLag
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), (∀ γ γ' : GL (Fin r) E, IsUn X γ → IsUn X γ' → botSpan (iota X 1 γ) = botSpan (iota X 1 γ') → γ = γ') ∧ ∀ U : Lag E r, (∃ γ : GL (Fin r) E, IsUn X γ ∧ botSpan (iota X 1 γ) = U.1) ∨ ∃ ξ : Fin r → E, ξ ≠ 0 ∧ herm X.Gm ξ ξ = 0 ∧ Sum.elim ξ 0 ᵥ* dblT X ∈ U.1 := by
  intro E _ _ _ r X
  refine ⟨fun γ γ' _ _ h => ?_, ?_⟩
  · refine inv_injective (Units.ext (Matrix.toLin'.injective (LinearMap.ext fun x => ?_)))
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mem_iota X, ← h, mem_iota]
  rintro ⟨U, g, hg, rfl⟩
  set I := (botSpan g).comap (coord X).toLinearMap with hI
  have hm : ∀ p, p ∈ I ↔ Sum.elim p.1 p.2 ᵥ* dblT X ∈ botSpan g := fun p => Iff.rfl
  have hiso : ∀ p ∈ I, ∀ q ∈ I, herm X.Gm p.1 q.1 - herm X.Gm p.2 q.2 = 0 := fun p hp q hq => by
    have := iso_of_mem hg ((hm p).1 hp) ((hm q).1 hq)
    rw [pair_dblT] at this
    exact (mul_eq_zero.1 this).resolve_left (by simp [DblPair.kappa_ne X])
  have hd : Module.finrank E I = r := by
    rw [hI, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_botSpan hg]
  obtain ⟨a1, -, -, -, -, -, a2, -⟩ :=
    (doubled_isotropic_structure X.Gm X.Gm_herm X.Gm_det).1 I hiso hd
  by_cases h0 : DoubledSpace.left I = ⊥
  · obtain ⟨δ, ⟨d1, d2⟩, -⟩ := a2.1 h0
    refine Or.inl ⟨δ⁻¹, fun x y => ?_, ?_⟩
    · rw [← d1, mulVec_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, one_mulVec]
    · ext v
      obtain ⟨⟨x, y⟩, rfl⟩ := (coord X).surjective v
      rw [coord_apply, mem_iota, inv_inv, ← d2, hm]
  · obtain ⟨ξ, hξ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    exact Or.inr ⟨ξ, hne, a1 ξ hξ ξ hξ, (hm (ξ, 0)).1 hξ⟩
end GlobalTheory.SW
