-- Prove2me | solution 1 for GlobalTheory.ConstHT.level_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:21:58.584371+00:00
-- url     : https://prove2.me/submissions/dab56ae4-d22a-4cdb-bcec-53522db7bcb3

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
import Theorems.hex_7f.hex_a9.Thm_GlobalTheory_ConstHT_hodgeTate_smul_val
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d3.hex_c3.Thm_GlobalTheory_PDivGroup_hodgeTate_val
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_33.hex_37.Thm_GlobalTheory_PDivGroup_pt_surjective
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT
open GlobalTheory.PDivLat
namespace GlobalTheory.ConstHT
theorem _root_.solution (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (O : Type) [CommRing O] [IsDomain O] [Algebra O C] [IsIntegrallyClosedIn O C]
    (G : PDivGroup p O) (hG : IsConst G) (h : ℕ) (b : Module.Basis (Fin h) ℤ_[p] G.Tate) (n : ℕ)
    (w : Cot O (G.dual.A n)) : ∃ c : Fin h → O, ∑ i, c i • (hodgeTate G (b i)).1 n = w := by
  obtain ⟨e⟩ := hG n
  let Lev : (Fin h → O) →ₗ[O] Cot O (G.dual.A n) :=
    (LinearMap.proj n ∘ₗ G.dual.omegaSub.subtype) ∘ₗ
      Fintype.linearCombination O (fun i => hodgeTate G (b i))
  have hLev : ∀ c, Lev c = ∑ i, c i • (hodgeTate G (b i)).1 n := fun c => by
    simp only [Lev, LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul]
    rfl
  have hpt : ∀ t : G.Tate, (hodgeTate G t).1 n ∈ LinearMap.range Lev := fun t => by
    refine ⟨fun i => (digit n (b.repr t i) : O), ?_⟩
    rw [hLev]
    conv_rhs => rw [← b.sum_repr t]
    rw [map_sum]
    change _ = ((∑ i, hodgeTate G (b.repr t i • b i) : G.dual.omega) : ∀ k, Cot O (G.dual.A k)) n
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hodgeTate_smul_val G _ _ n).symm
  let β : Module.Basis (Fin (p ^ (n * G.height))) O (G.A n) :=
    (Pi.basisFun O (Fin (p ^ (n * G.height)))).map e.symm.toLinearEquiv
  let γ : Fin (p ^ (n * G.height)) → (G.A n →ₐ[O] O) := fun k =>
    (Pi.evalAlgHom O (fun _ => O) k).comp (e : G.A n →ₐ[O] _)
  have hγ : ∀ k, β.coord k = (γ k).toLinearMap := fun k => LinearMap.ext fun x => by
    simp [β, γ]
  have hmem : ∀ k, dUnit O (toConv (γ k).toLinearMap : CartierDual O (G.A n)) ∈
      LinearMap.range Lev := fun k => by
    obtain ⟨t, ht⟩ := G.pt_surjective C n (γ k)
    have := hodgeTate_val t n
    simp only at ht
    rw [ht] at this
    rw [← this]
    exact hpt t
  obtain ⟨φ, rfl⟩ := AugCot.d_surjective _ w
  have hφ : φ = ∑ k, φ.ofConv (β k) • (toConv (γ k).toLinearMap : CartierDual O (G.A n)) := by
    refine WithConv.ofConv_injective ?_
    conv_lhs => rw [← β.sum_dual_apply_smul_coord φ.ofConv]
    change _ = CartierDual.toDual O (G.A n) _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hγ]
    rfl
  suffices hw : AugCot.d (counitAlgHom O (G.dual.A n)) φ ∈ LinearMap.range Lev by
    obtain ⟨c, hc⟩ := hw
    exact ⟨c, (hLev c).symm.trans hc⟩
  rw [hφ, map_sum]
  exact Submodule.sum_mem _ fun k _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hmem k)
end GlobalTheory.ConstHT
