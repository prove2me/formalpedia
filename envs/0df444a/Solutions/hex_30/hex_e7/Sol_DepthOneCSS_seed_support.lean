-- Prove2me | solution 1 for DepthOneCSS.seed_support
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:57:18.585502+00:00
-- url     : https://prove2.me/submissions/7a91dd36-4b59-49de-9164-507980dea9c8

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_30e7da15

lemma mem_perp {ι : Type*} [Fintype ι] (Y : Submodule (ZMod 2) (BVec ι)) (x : BVec ι) :
    x ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ x = 0 := by
  simp [perp, LinearMap.BilinForm.mem_orthogonal_iff]

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) : x ∈ prodSub A B ↔ x ∘ Sum.inl ∈ A ∧ x ∘ Sum.inr ∈ B := Iff.rfl

lemma add_self_mat {m n : Type*} (X : Matrix m n (ZMod 2)) : X + X = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (X i j)

lemma dot_split (w x : BVec (σ ⊕ κ)) :
    w ⬝ᵥ x = (w ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) + (w ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma mem_perp_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ perp (prodSub A B) ↔ x ∘ Sum.inl ∈ perp A ∧ x ∘ Sum.inr ∈ perp B := by
  simp only [mem_perp]
  constructor
  · intro h
    constructor
    · intro z hz
      have hm : (Sum.elim z 0 : BVec (σ ⊕ κ)) ∈ prodSub A B := by
        rw [mem_prodSub, Sum.elim_comp_inl, Sum.elim_comp_inr]
        exact ⟨hz, B.zero_mem⟩
      have := h _ hm
      rw [dot_split, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_dotProduct, add_zero] at this
      exact this
    · intro y hy
      have hm : (Sum.elim 0 y : BVec (σ ⊕ κ)) ∈ prodSub A B := by
        rw [mem_prodSub, Sum.elim_comp_inl, Sum.elim_comp_inr]
        exact ⟨A.zero_mem, hy⟩
      have := h _ hm
      rw [dot_split, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_dotProduct, zero_add] at this
      exact this
  · rintro ⟨h1, h2⟩ w hw
    rw [mem_prodSub] at hw
    rw [dot_split, h1 _ hw.1, h2 _ hw.2, add_zero]

lemma matEinvT_transpose (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matEinvT M N)ᵀ = Matrix.fromBlocks 1 M N (1 + N * M) := by
  unfold matEinvT
  rw [Matrix.fromBlocks_transpose]
  simp [Matrix.transpose_add, Matrix.transpose_mul]

lemma matE_mul (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matE M N * (matEinvT M N)ᵀ = 1 := by
  rw [matEinvT_transpose]
  unfold matE
  rw [Matrix.fromBlocks_multiply]
  have b1 : (1 + M * N) * 1 + M * N = (1 : Matrix σ σ (ZMod 2)) := by
    rw [Matrix.mul_one, add_assoc, add_self_mat, add_zero]
  have b2 : (1 + M * N) * M + M * (1 + N * M) = 0 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    exact add_self_mat _
  have b3 : N * (1 : Matrix σ σ (ZMod 2)) + (1 : Matrix κ κ (ZMod 2)) * N = 0 := by
    rw [Matrix.mul_one, Matrix.one_mul]; exact add_self_mat _
  have b4 : N * M + 1 * (1 + N * M) = (1 : Matrix κ κ (ZMod 2)) := by
    rw [Matrix.one_mul, ← add_assoc, add_comm (N * M) 1, add_assoc, add_self_mat, add_zero]
  rw [b1, b2, b3, b4, Matrix.fromBlocks_one]

lemma w0_inl (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    ((matEinvT M N)ᵀ *ᵥ v) ∘ Sum.inl = parities M v := by
  rw [matEinvT_transpose, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Matrix.one_mulVec]
  rfl

lemma mem_QX (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SX ↔ (matEinvT M N)ᵀ *ᵥ v ∈ prodSub S.SX K.SX := by
  have h1 := matE_mul M N
  have h2 : (matEinvT M N)ᵀ * matE M N = 1 := mul_eq_one_comm.mp h1
  show v ∈ (prodSub S.SX K.SX).map (matE M N).mulVecLin ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    exact hx
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

lemma mem_perp_QZ (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ perp (coupledCode S K M N).SZ ↔ (matEinvT M N)ᵀ *ᵥ v ∈ perp (prodSub S.SZ K.SZ) := by
  have key : ∀ w, (matEinvT M N *ᵥ w) ⬝ᵥ v = w ⬝ᵥ ((matEinvT M N)ᵀ *ᵥ v) := by
    intro w
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact dotProduct_comm _ _
  show v ∈ perp ((prodSub S.SZ K.SZ).map (matEinvT M N).mulVecLin) ↔ _
  rw [mem_perp, mem_perp]
  constructor
  · intro h w hw
    rw [← key]
    exact h _ ⟨w, hw, rfl⟩
  · rintro h y ⟨w, hw, rfl⟩
    rw [Matrix.mulVecLin_apply, key]
    exact h w hw

lemma wt_split (v : BVec (σ ⊕ κ)) :
    wt v = (univ.filter fun i => v (Sum.inl i) ≠ 0).card +
      (univ.filter fun q => v (Sum.inr q) ≠ 0).card := by
  unfold wt supp
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]

lemma parities_apply (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) (i : σ) :
    parities M v i = v (Sum.inl i) + ∑ q, M i q * v (Sum.inr q) := rfl

lemma zmod2_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

lemma wt_parities_le (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    wt (parities M v) ≤ (univ.filter fun i => v (Sum.inl i) ≠ 0).card +
      ∑ q ∈ univ.filter (fun q => v (Sum.inr q) ≠ 0), setsContaining M q := by
  unfold wt
  calc (supp (parities M v)).card
      ≤ ((univ.filter fun i => v (Sum.inl i) ≠ 0) ∪
          (univ.filter (fun q => v (Sum.inr q) ≠ 0)).biUnion
            (fun q => univ.filter fun i => M i q = 1)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_union, Finset.mem_biUnion]
        by_cases h0 : v (Sum.inl i) = 0
        · right
          rw [parities_apply, h0, zero_add] at hi
          obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
          refine ⟨q, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro h; apply hq; rw [h, mul_zero]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hM : M i q ≠ 0 := by intro h; apply hq; rw [h, zero_mul]
            exact zmod2_ne_zero _ hM
        · left
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h0
    _ ≤ (univ.filter fun i => v (Sum.inl i) ≠ 0).card +
          ((univ.filter (fun q => v (Sum.inr q) ≠ 0)).biUnion
            (fun q => univ.filter fun i => M i q = 1)).card := Finset.card_union_le _ _
    _ ≤ _ := by
        gcongr
        exact Finset.card_biUnion_le

end P2M_30e7da15

open P2M_30e7da15

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ v ∈ (coupledCode S K M N).LX, parities M v ∈ S.LX) ∧
    (SetsDisjoint M → S.dX ≤ (coupledCode S K M N).dX) ∧
    (∀ k : ℕ, 0 < k → (∀ q, setsContaining M q ≤ k) →
      S.dX ≤ (k : ℕ∞) * (coupledCode S K M N).dX) ∧
    (∀ K' : CSSCode κ, K'.IsValid → (coupledCode S K' M 0).dX ≤ S.dX) := by
  have claim1 : ∀ v ∈ (coupledCode S K M N).LX, parities M v ∈ S.LX := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [mem_perp_QZ, mem_perp_prodSub, w0_inl] at hv1
    rw [mem_QX, mem_prodSub, w0_inl] at hv2
    refine ⟨hv1.1, fun h => hv2 ⟨h, ?_⟩⟩
    rw [hK0]
    exact hv1.2
  have hS_le : ∀ v ∈ (coupledCode S K M N).LX, S.dX ≤ (wt (parities M v) : ℕ∞) := by
    intro v hv
    unfold CSSCode.dX
    exact iInf₂_le (parities M v) (claim1 v hv)
  refine ⟨claim1, ?_, ?_, ?_⟩
  · intro hdisj
    show S.dX ≤ ⨅ v ∈ (coupledCode S K M N).LX, (wt v : ℕ∞)
    refine le_iInf₂ (fun v hv => ?_)
    have hb : wt (parities M v) ≤ wt v := by
      refine (wt_parities_le M v).trans ?_
      rw [wt_split v]
      gcongr
      calc ∑ q ∈ univ.filter (fun q => v (Sum.inr q) ≠ 0), setsContaining M q
          ≤ ∑ q ∈ univ.filter (fun q => v (Sum.inr q) ≠ 0), 1 := by
            apply Finset.sum_le_sum
            intro q _
            apply Finset.card_le_one.mpr
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact hdisj q a b ha hb
        _ = (univ.filter fun q => v (Sum.inr q) ≠ 0).card := by simp
    calc S.dX ≤ (wt (parities M v) : ℕ∞) := hS_le v hv
      _ ≤ (wt v : ℕ∞) := by exact_mod_cast hb
  · intro k hk hks
    have hk0 : (k : ℕ∞) ≠ 0 := by exact_mod_cast hk.ne'
    show S.dX ≤ (k : ℕ∞) * ⨅ v ∈ (coupledCode S K M N).LX, (wt v : ℕ∞)
    rw [ENat.mul_iInf_of_ne hk0]
    refine le_iInf (fun v => ?_)
    rw [ENat.mul_iInf_of_ne hk0]
    refine le_iInf (fun hv => ?_)
    have hb : wt (parities M v) ≤ k * wt v := by
      refine (wt_parities_le M v).trans ?_
      rw [wt_split v]
      have h1 : ∑ q ∈ univ.filter (fun q => v (Sum.inr q) ≠ 0), setsContaining M q
          ≤ k * (univ.filter fun q => v (Sum.inr q) ≠ 0).card := by
        calc ∑ q ∈ univ.filter (fun q => v (Sum.inr q) ≠ 0), setsContaining M q
            ≤ ∑ q ∈ univ.filter (fun q => v (Sum.inr q) ≠ 0), k :=
              Finset.sum_le_sum (fun q _ => hks q)
          _ = k * (univ.filter fun q => v (Sum.inr q) ≠ 0).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : (univ.filter fun i => v (Sum.inl i) ≠ 0).card ≤
          k * (univ.filter fun i => v (Sum.inl i) ≠ 0).card :=
        Nat.le_mul_of_pos_left _ hk
      rw [mul_add]
      exact Nat.add_le_add h2 h1
    calc S.dX ≤ (wt (parities M v) : ℕ∞) := hS_le v hv
      _ ≤ ((k * wt v : ℕ) : ℕ∞) := by exact_mod_cast hb
      _ = (k : ℕ∞) * (wt v : ℕ∞) := by push_cast; rfl
  · intro K' _
    show (⨅ v ∈ (coupledCode S K' M 0).LX, (wt v : ℕ∞)) ≤ ⨅ a ∈ S.LX, (wt a : ℕ∞)
    refine le_iInf₂ (fun a ha => ?_)
    have hw : (matEinvT M 0)ᵀ *ᵥ (Sum.elim a 0 : BVec (σ ⊕ κ)) = Sum.elim a 0 := by
      rw [matEinvT_transpose, Matrix.fromBlocks_mulVec]
      simp
    have hmem : (Sum.elim a 0 : BVec (σ ⊕ κ)) ∈ (coupledCode S K' M 0).LX := by
      refine ⟨?_, ?_⟩
      · rw [mem_perp_QZ, hw, mem_perp_prodSub, Sum.elim_comp_inl, Sum.elim_comp_inr]
        exact ⟨ha.1, (perp K'.SZ).zero_mem⟩
      · rw [mem_QX, hw, mem_prodSub, Sum.elim_comp_inl]
        intro h
        exact ha.2 h.1
    calc (⨅ v ∈ (coupledCode S K' M 0).LX, (wt v : ℕ∞))
        ≤ (wt (Sum.elim a 0 : BVec (σ ⊕ κ)) : ℕ∞) := iInf₂_le _ hmem
      _ = (wt a : ℕ∞) := by
          rw [wt_split]
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false,
            Finset.filter_false, Finset.card_empty, add_zero]
          unfold wt supp
          congr 1
