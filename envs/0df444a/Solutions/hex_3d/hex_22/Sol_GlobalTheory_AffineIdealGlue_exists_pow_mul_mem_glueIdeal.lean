-- Prove2me | solution 1 for GlobalTheory.AffineIdealGlue.exists_pow_mul_mem_glueIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:37.797522+00:00
-- url     : https://prove2.me/submissions/73e6f77a-dd52-4e07-b8be-e65e270afc56

import Mathlib
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatible
import Theorems.hex_50.hex_4c.Thm_GlobalTheory_AffineIdealGlue_res_res
import Theorems.hex_e5.hex_35.Thm_GlobalTheory_AffineIdealGlue_mem_glueIdeal
import Theorems.hex_f4.hex_6e.Thm_GlobalTheory_AffineIdealGlue_res_mem
import Theorems.hex_31.hex_95.Thm_GlobalTheory_AffineIdealGlue_exists_pow_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.AffineIdealGlue
variable {X : Scheme.{0}}
variable {𝒜 : Set X.affineOpens} {k : ∀ W : X.affineOpens, Ideal Γ(X, W)}
  (hk : ∀ W ∈ 𝒜, ∀ (W' : X.affineOpens) (h : W' ≤ W),
    (k W).map (X.presheaf.map (homOfLE h).op).hom = k W')
include hk
namespace GlobalTheory.AffineIdealGlue
theorem _root_.solution (h𝒜 : ∀ W ∈ 𝒜, ∀ W' : X.affineOpens, W' ≤ W → W' ∈ 𝒜)
    (hcov : ∀ x : X, ∃ W ∈ 𝒜, x ∈ W.1) (U : X.affineOpens) (f a : Γ(X, U))
    (ha : ∀ W ∈ 𝒜, ∀ h : W.1 ≤ X.basicOpen f,
      (X.presheaf.map (homOfLE (h.trans (X.basicOpen_le f))).op).hom a ∈ k W) :
    ∃ m : ℕ, f ^ m * a ∈ glueIdeal 𝒜 k U := by
  classical
  have hloc : ∀ y : U.1, ∃ h : Γ(X, U), y.1 ∈ X.basicOpen h ∧ X.affineBasicOpen h ∈ 𝒜 ∧
      ∃ m : ℕ, (X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom (f ^ m * a) ∈
        k (X.affineBasicOpen h) := by
    intro y
    obtain ⟨W0, hW0, hyW0⟩ := hcov y.1
    obtain ⟨h, hhW0, hyh⟩ := U.2.exists_basicOpen_le (V := W0.1) ⟨y.1, hyW0⟩ y.2
    have hB : X.affineBasicOpen h ∈ 𝒜 := h𝒜 W0 hW0 _ hhW0
    refine ⟨h, hyh, hB, ?_⟩
    have hle : X.basicOpen ((X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom f) ≤
        X.basicOpen f := by
      rw [Scheme.basicOpen_res]; exact inf_le_right
    obtain ⟨m, hm⟩ := exists_pow_mul_mem hk hB
      ((X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom f)
      ((X.presheaf.map (homOfLE (X.basicOpen_le h)).op).hom a) (by
        have hmem := ha (X.affineBasicOpen _) (h𝒜 _ hB _ (X.affineBasicOpen_le _)) hle
        erw [res_res]; exact hmem)
    refine ⟨m, ?_⟩
    rw [map_mul, map_pow]; exact hm
  choose h hyh hB m hm using hloc
  obtain ⟨F, hF⟩ := U.2.isCompact.elim_finite_subcover (fun y => (X.basicOpen (h y) : Set X))
    (fun y => (X.basicOpen (h y)).isOpen) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyh ⟨y, hy⟩⟩)
  have hspan : Ideal.span (h '' ↑F) = ⊤ := by
    rw [← U.2.self_le_iSup_basicOpen_iff]
    intro z hz
    obtain ⟨y, hyF, hzy⟩ : ∃ y ∈ F, z ∈ X.basicOpen (h y) := by simpa using hF hz
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨h y, y, hyF, rfl⟩, hzy⟩
  refine ⟨∑ y ∈ F, m y, mem_glueIdeal.2 fun W hW hWU => ?_⟩
  set ρ := (X.presheaf.map (homOfLE (show W.1 ≤ U.1 from hWU)).op).hom with hρ
  have hspanW : Ideal.span (ρ '' (h '' ↑F)) = ⊤ := by
    rw [← Ideal.map_span, hspan, Ideal.map_top]
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (k W) _ hspanW _ ?_
  rintro ⟨_, _, ⟨y, hyF, rfl⟩, rfl⟩

  have hBy : (X.presheaf.map (homOfLE (X.basicOpen_le (h y))).op).hom
      (f ^ (∑ y ∈ F, m y) * a) ∈ k (X.affineBasicOpen (h y)) := by
    have hle : m y ≤ ∑ y ∈ F, m y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hyF
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul]
    exact Ideal.mul_mem_left _ _ (hm y)
  obtain ⟨n, hn⟩ := exists_pow_mul_mem hk hW (ρ (h y)) (ρ (f ^ (∑ y ∈ F, m y) * a)) (by
    have hle : (X.affineBasicOpen (ρ (h y))) ≤ X.affineBasicOpen (h y) := by
      change X.basicOpen (ρ (h y)) ≤ X.basicOpen (h y)
      rw [hρ, Scheme.basicOpen_res]; exact inf_le_right
    have := res_mem hk (hB y) hle hBy
    erw [res_res] at this
    rw [hρ]
    erw [res_res]
    exact this)
  exact ⟨n, hn⟩
end GlobalTheory.AffineIdealGlue
