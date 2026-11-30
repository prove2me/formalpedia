-- Prove2me | solution 1 for GlobalTheory.DegCnt.Kill.kill_Th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:48:47.956305+00:00
-- url     : https://prove2.me/submissions/f1901bdb-446f-428e-bcf1-151d476b73f9

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_DegCnt_Kill_swap0
import Theorems.hex_54.hex_32.Thm_GlobalTheory_DegCnt_Kill_orth_Xa
import Theorems.hex_3c.hex_c1.Thm_GlobalTheory_DegCnt_Kill_iso_Xa
import Theorems.hex_dc.hex_68.Thm_GlobalTheory_DegCnt_Kill_kill_ideal_V0
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_35.Thm_GlobalTheory_HermLat_isLatMod_top_bot_iff
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_5e.hex_7d.Thm_GlobalTheory_UnimodQuot_exists_lattice_rep
import Theorems.hex_96.hex_63.Thm_GlobalTheory_UnimodQuot_exists_smul_mem
import Theorems.hex_d1.hex_3e.Thm_GlobalTheory_UnimodQuot_mem_of_perp_perp
import Theorems.hex_00.hex_eb.Thm_GlobalTheory_UnimodQuot_mem_one_iff
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_UnimodQuot_star_mem_one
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [FiniteDimensional K V]
namespace GlobalTheory.DegCnt.Kill
theorem _root_.solution (N : NF H r) {Λ : Submodule (𝓞 K) V} (hU : IsUnimod H Λ) (hF : IsFrame N.F Λ N.aa)
    (hF' : IsFrame N.F' Λ N.aa) {𝔠 : Ideal (𝓞 K)} (hT : ∀ x ∈ 𝔠, (N.T : 𝓞 K) ∣ x)
    (hD : ∀ (l : ℕ) (hl : l ≤ r + 1), l ≤ N.j → Dl N.F N.F' l hl ≠ 0 → ∀ x ∈ 𝔠,
      ∀ y ∈ ipow N.𝔡 (2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)),
        (x : K) * y / Dl N.F N.F' l hl ∈ (1 : Submodule (𝓞 K) K) ∧
        (x : K) * y / star (Dl N.F N.F' l hl) ∈ (1 : Submodule (𝓞 K) K)) :
    𝔠 ^ 3 • dual H (latTh N.F N.F' Λ) ≤ latTh N.F N.F' Λ := by
  have hL := (isLatMod_top_bot_iff Λ).1 hU.1
  have hint : ∀ y ∈ Λ, ∀ x ∈ Λ, H.B y x ∈ (1 : Submodule (𝓞 K) K) := by
    intro y hy
    rw [← hU.2, mem_dual_iff] at hy
    exact hy.2
  set W := wSp N.F N.F' with hW
  have hUV : N.F.X ⊔ N.F'.X ≤ V0 N.F N.F' := le_sup_left
  have hIU : II N.F N.F' ≤ N.F.X ⊔ N.F'.X := inf_le_left.trans le_sup_left
  have hWU : W ≤ uPerp N.F N.F' := fun y hy =>
    (mem_perp_iff H _ y).2 fun x hx => (mem_perp_iff H _ y).1 hy x (hUV hx)
  have hWI : W ≤ perp H (II N.F N.F') := fun y hy =>
    (mem_perp_iff H _ y).2 fun x hx => (mem_perp_iff H _ y).1 hy x (hUV (hIU hx))
  have hIW : II N.F N.F' ≤ W := by
    intro y hy
    rw [hW, wSp, mem_perp_iff]
    intro x hx
    apply swap0
    have : V0 N.F N.F' ≤ LinearMap.ker (H.B.flip y) := by
      refine sup_le (sup_le (fun x hx => iso_Xa N.F hx hy.1) (fun x hx => iso_Xa N.F' hx hy.2)) ?_
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact swap0 (orth_Xa N.F N.F.zperp hy.1)
      · exact swap0 (orth_Xa N.F' N.F'.zperp hy.2)
    exact this hx
  have hin : ∀ y ∈ W, y ∈ Λ ⊔ rs (𝓞 K) (II N.F N.F') → y ∈ latTh N.F N.F' Λ := by
    intro y hy h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨⟨Submodule.add_mem_sup ⟨ha, hWI ?_⟩ hb, hWU hy⟩, hy⟩
    simpa using W.sub_mem hy (hIW hb)
  have key : ∀ γ₁ ∈ 𝔠, ∀ γ₂ ∈ 𝔠, ∀ γ₃ ∈ 𝔠, ∀ y ∈ dual H (latTh N.F N.F' Λ),
      γ₁ • γ₂ • γ₃ • y ∈ latTh N.F N.F' Λ := by
    intro γ₁ h₁ γ₂ h₂ γ₃ h₃ y hy
    rw [mem_dual_iff] at hy
    have hyW : y ∈ W := (Submodule.span_le.2 fun x hx => hx.2) hy.1
    have hx : ∀ x : ↥(Λ ⊓ rs (𝓞 K) W), IsIntegral ℤ (H.B x y) := by
      intro x
      rw [← mem_one_iff, ← H.herm]
      exact star_mem_one (hy.2 x (hin x x.2.2 (Submodule.mem_sup_left x.2.1)))
    let φ : ↥(Λ ⊓ rs (𝓞 K) W) →ₗ[𝓞 K] 𝓞 K :=
      { toFun := fun x => ⟨H.B x y, hx x⟩
        map_add' := fun a b => by
          apply RingOfIntegers.ext
          show H.B ((a : V) + b) y = H.B a y + H.B b y
          simp
        map_smul' := fun a b => by
          apply RingOfIntegers.ext
          show H.B (a • (b : V)) y = algebraMap (𝓞 K) K a * H.B b y
          rw [← algebraMap_smul K a, map_smul]
          rfl }
    obtain ⟨y', hy', h'⟩ := exists_lattice_rep H hU W φ
    have hd : y' - y ∈ V0 N.F N.F' := by
      apply mem_of_perp_perp H
      intro v hv
      obtain ⟨s, hs⟩ := exists_smul_mem hL v
      have hc := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) s.2
      have h1 : H.B (algebraMap (𝓞 K) K s • v) y' = H.B (algebraMap (𝓞 K) K s • v) y :=
        h' ⟨_, by rw [algebraMap_smul]; exact hs, W.smul_mem _ hv⟩
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at h1
      rw [map_sub, smul_right_injective K hc h1, sub_self]
    have h3 := kill_ideal_V0 N hint hF hF' hT hD hd (fun p hp hp' => by
      rw [map_sub, LinearMap.sub_apply, (mem_perp_iff H _ y).1 hyW p hp', sub_zero]
      exact hint _ hy' _ hp) h₁ h₂ h₃
    refine hin _ ((rs (𝓞 K) W).smul_mem _ ((rs (𝓞 K) W).smul_mem _ ((rs (𝓞 K) W).smul_mem _ hyW))) ?_
    have h4 := sub_mem (Submodule.mem_sup_left (Λ.smul_mem γ₁ (Λ.smul_mem γ₂ (Λ.smul_mem γ₃ hy')))) h3
    simpa [smul_sub] using h4
  rw [pow_three, mul_smul, mul_smul, Submodule.smul_le]
  intro γ₁ h₁ m hm
  refine Submodule.smul_induction_on hm (fun γ₂ h₂ m' hm' => ?_)
    (fun a b ha hb => by rw [smul_add]; exact add_mem ha hb)
  exact Submodule.smul_induction_on hm' (fun γ₃ h₃ y hy => key γ₁ h₁ γ₂ h₂ γ₃ h₃ y hy)
    (fun a b ha hb => by rw [smul_add, smul_add]; exact add_mem ha hb)
end GlobalTheory.DegCnt.Kill
