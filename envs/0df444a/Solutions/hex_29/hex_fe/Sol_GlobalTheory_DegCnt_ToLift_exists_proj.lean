-- Prove2me | solution 1 for GlobalTheory.DegCnt.ToLift.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:50:02.962699+00:00
-- url     : https://prove2.me/submissions/4acf8b94-6e99-42d3-bed3-226f4ad9a059

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_86.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIotaStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTerm
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
omit [NumberField K] [StarRing K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.ToLift
theorem _root_.solution (hS : S = C ⊔ I) (hd : C ⊓ I = ⊥) : ∃ p : V →ₗ[K] V, (∀ x ∈ S, p x ∈ C) ∧
    (∀ x, x - p x ∈ I) ∧ (∀ x ∈ I, p x = 0) ∧ ∀ x ∈ C, p x = x := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hc : IsCompl (C ⊔ W) I := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxJ hxI
      obtain ⟨c, hc, w, hw, rfl⟩ := Submodule.mem_sup.1 hxJ
      have hcS : c ∈ S := hS ▸ Submodule.mem_sup_left hc
      have hxS : c + w ∈ S := hS ▸ Submodule.mem_sup_right hxI
      have hwS : w ∈ S := by simpa using S.sub_mem hxS hcS
      have hw0 : w = 0 := (Submodule.disjoint_def.1 hW.disjoint) w hwS hw
      subst hw0
      rw [add_zero] at hxI ⊢
      have hcCI : c ∈ C ⊓ I := Submodule.mem_inf.2 ⟨hc, hxI⟩
      rw [hd] at hcCI
      exact hcCI
    · rw [codisjoint_iff, sup_right_comm, ← hS]
      exact hW.sup_eq_top
  have hI0 : ∀ x ∈ I, (C ⊔ W).projection I hc x = 0 := fun x hx =>
    Submodule.projection_apply_of_mem_right hc hx
  have hC1 : ∀ x ∈ C, (C ⊔ W).projection I hc x = x := fun x hx =>
    Submodule.projection_apply_of_mem_left hc (Submodule.mem_sup_left hx)
  refine ⟨(C ⊔ W).projection I hc, ?_, fun x => Submodule.sub_projection_mem hc x, hI0, hC1⟩
  intro x hx
  rw [hS] at hx
  obtain ⟨c, hc', i, hi, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, hC1 c hc', hI0 i hi, add_zero]
  exact hc'
end GlobalTheory.DegCnt.ToLift
