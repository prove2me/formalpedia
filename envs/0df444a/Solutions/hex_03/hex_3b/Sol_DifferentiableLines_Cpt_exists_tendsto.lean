-- Prove2me | solution 1 for DifferentiableLines.Cpt.exists_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:52:22.255129+00:00
-- url     : https://prove2.me/submissions/b95b1ddd-3a52-4871-8c35-afa9bc97536f

import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
import Theorems.hex_8e.hex_26.Thm_DifferentiableLines_Cpt_valR_eq_gm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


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
open DifferentiableLines DifferentiableLines.Cpt
open AlgebraicGeometry CategoryTheory Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
variable {B : Type} (𝒰 : Ultrafilter B)
variable {X : Scheme.{0}} (e : B → (Sp ℂ ⟶ X))
namespace DifferentiableLines.Cpt
theorem _root_.solution {R : Type} [CommRing R] (p : X ⟶ Sp R) [IsProper p] (σ : R →+* ℂ)
    (he : ∀ b, e b ≫ p = spMap σ) : ∃ y : Sp ℂ ⟶ X, y ≫ p = spMap σ ∧ Tendsto e 𝒰 (𝓝 y) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => ((U : X.Opens) : Set X))
    (fun U => U.1.isOpen) fun x _ => by
      obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩
  obtain ⟨⟨U, hU⟩, -, h⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (is := (t : Set X.affineOpens))
    (P := fun U b => ⊤ ≤ e b ⁻¹ᵁ U.1) t.finite_toSet).1 (Eventually.of_forall fun b => by
      obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (e b (IsLocalRing.closedPoint ℂ))))
      exact ⟨U, hU, (le_preimage_iff _ _).2 hx⟩)
  let φ : Γ(X, U) ⟶ CommRingCat.of (K 𝒰) := CommRingCat.ofHom (gmHom 𝒰 e U h)
  let z : Sp (K 𝒰) ⟶ X := Spec.map φ ≫ IsAffineOpen.fromSpec hU
  have hz : ⊤ ≤ z ⁻¹ᵁ U := le_preimage_specMap_fromSpec hU φ
  have H : ∀ f, valR z U f = gm 𝒰 e U f := fun f => by
    rw [valR_eq z U hz, valMap_specMap_fromSpec hU φ hz]; rfl
  have hw : z ≫ p = spMap (algebraMap (V 𝒰) (K 𝒰)) ≫ spMap ((cst 𝒰).comp σ) := by
    rw [← Spec.map_comp, ← Spec.map_preimage (z ≫ p)]
    congr 1
    ext a
    refine (valR_constFn p z U hz a).symm.trans ((H _).trans ?_)
    exact Germ.coe_eq.2 (h.mono fun b hb => valR_constFn_of_over p σ _ (he b) U hb a)
  have hex : ValuativeCriterion.Existence p :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ p inferInstance).1
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l : Sp (V 𝒰) ⟶ X, spMap (algebraMap (V 𝒰) (K 𝒰)) ≫ l = z ∧
      l ≫ p = spMap ((cst 𝒰).comp σ) := by
    obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hex
      { R := V 𝒰, K := K 𝒰, i₁ := z, i₂ := spMap ((cst 𝒰).comp σ), commSq := ⟨hw⟩ }).exists_lift
    exact ⟨l, hl₁, hl₂⟩
  refine ⟨spMap (st 𝒰) ≫ l, ?_, tendsto_iff.2 fun W hW => ?_⟩
  · rw [Category.assoc, hl₂, ← Spec.map_comp]
    congr 1
    ext a
    exact st_cst 𝒰 _
  · have hl : ⊤ ≤ l ⁻¹ᵁ W := by
      have h₁ : l (spMap (st 𝒰) (IsLocalRing.closedPoint ℂ)) ∈ W := (le_preimage_iff _ W).1 hW
      have h₂ : spMap (st 𝒰) (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint (V 𝒰) :=
        IsLocalRing.comap_closedPoint (st 𝒰)
      exact (le_preimage_iff l W).2 (h₂ ▸ h₁)
    have hzW : ⊤ ≤ z ⁻¹ᵁ W := hl₁ ▸ fun s _ => hl (Set.mem_univ _)
    obtain ⟨h₁, h₂⟩ := valR_eq_gm 𝒰 e hU h z hz H W hzW
    refine ⟨h₁, fun f => ?_⟩
    have h₃ := tendsto_st 𝒰 (valR l W f)
    rw [← valR_spMap_comp (st 𝒰) l W hl] at h₃
    have h₄ := valR_spMap_comp (algebraMap (V 𝒰) (K 𝒰)) l W hl f
    rw [hl₁, h₂] at h₄
    have h₅ : ((valR l W f : V 𝒰) : K 𝒰) = gm 𝒰 e W f := h₄.symm
    rw [h₅] at h₃
    exact h₃
end DifferentiableLines.Cpt
