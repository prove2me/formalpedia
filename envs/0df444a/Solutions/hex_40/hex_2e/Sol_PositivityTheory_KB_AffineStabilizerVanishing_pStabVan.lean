-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.pStabVan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:03:10.235905+00:00
-- url     : https://prove2.me/submissions/b4f17070-f22d-48e2-813c-46c0009bdb8c

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
import Theorems.hex_2b.hex_3d.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_alg_inj
import Theorems.hex_23.hex_3d.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_toK_val
import Theorems.hex_37.hex_93.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_toK_inj
import Theorems.hex_31.hex_74.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_toK_stab
import Theorems.hex_b2.hex_c6.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_conj
import Theorems.hex_ee.hex_ed.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_gamma
import Theorems.hex_2d.hex_b1.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_blk_top
import Theorems.hex_65.hex_32.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_blk_low
import Theorems.hex_79.hex_74.Thm_PositivityTheory_KB_AffineStabilizerVanishing_ev_cmap
import Theorems.hex_19.hex_07.Thm_PositivityTheory_KB_AffineStabilizerVanishing_ev_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution : PStabVan := by
  intro _hCh hEv hAff L _ _ hC k hk π hπ n r hn _hr c ⟨i, hi⟩ F hF hdF H hH w hw
  obtain ⟨y, G, γ, hG, hγ⟩ := aff_gamma π hπ n r hn c i hi
  set q := qel L (n + r) π hπ.ne_zero with hq
  have hex : ∀ h : H, ∃ x : Gm L (n + r), toK L (n + r) x =
      G⁻¹ * toK L (n + r) (stab (𝓞 L) n (n + r) (Nat.le_add_right n r) (h : Gm L n)) * G := by
    intro h
    obtain ⟨_, ⟨δ, rfl⟩, hx⟩ := hH h h.2
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hx
    refine ⟨γ⁻¹ * δ * γ, ?_⟩
    have hδ : toK L (n + r) δ =
        q * toK L (n + r) (c * stab (𝓞 L) n (n + r) (Nat.le_add_right n r) (h : Gm L n) * c⁻¹) * q⁻¹ := by
      rw [← hx]; group
    rw [map_mul, map_mul, map_inv, hγ, hδ, map_mul, map_mul, map_inv]
    group
  choose fx hfx using hex
  let f : H →* Gm L (n + r) := MonoidHom.mk' fx (fun a b => aff_toK_inj _ (by
    rw [map_mul, hfx, hfx, hfx, Subgroup.coe_mul, map_mul, map_mul]
    group))
  have hf : ∀ h : H, toK L (n + r) (f h) =
      G⁻¹ * toK L (n + r) (stab (𝓞 L) n (n + r) (Nat.le_add_right n r) (h : Gm L n)) * G := hfx
  have hM : ∀ h : H, (toK L (n + r) (f h) : Matrix (Fin (n + r)) (Fin (n + r)) L) =
      (stab L n (n + r) (Nat.le_add_right n r) (toK L n h) : Matrix (Fin (n + r)) (Fin (n + r)) L) +
        vecMulVec (((stab L n (n + r) (Nat.le_add_right n r) (toK L n h) : Matrix (Fin (n + r)) (Fin (n + r)) L) - 1)
          *ᵥ y) (Pi.single (Fin.natAdd n i) 1) := by
    intro h
    rw [hf, aff_toK_stab]
    exact aff_conj n r i (toK L n h) y G hG
  have hblock : ∀ x : H, ∃ B : Matrix (Fin n) (Fin r) (𝓞 L),
      (f x : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (H.subtype x : Matrix (Fin n) (Fin n) (𝓞 L)) B 0 1) := by
    intro x
    refine ⟨fun a b => (f x : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) (Fin.castAdd r a) (Fin.natAdd n b), ?_⟩
    refine Matrix.ext fun a b => ?_
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rcases a with a | a <;> rcases b with b | b
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁]
      apply aff_alg_inj
      rw [← aff_toK_val, hM, aff_blk_top]
      rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      show (f x : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) (Fin.natAdd n a) (Fin.castAdd r b) = 0
      apply aff_alg_inj
      rw [map_zero, ← aff_toK_val, hM, aff_blk_low, Matrix.one_apply, if_neg]
      intro hh
      have := congrArg Fin.val hh
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      show (f x : Matrix (Fin (n + r)) (Fin (n + r)) (𝓞 L)) (Fin.natAdd n a) (Fin.natAdd n b) =
        (1 : Matrix (Fin r) (Fin r) (𝓞 L)) a b
      apply aff_alg_inj
      rw [← aff_toK_val, hM, aff_blk_low, Matrix.one_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg (fun hh => hab (Fin.ext (by
        have := congrArg Fin.val hh; simp only [Fin.val_natAdd] at this; omega))), map_zero]
  have key : ∀ h : H, q * toK L (n + r) (c * stab (𝓞 L) n (n + r) (Nat.le_add_right n r) ((h : Gm L n) * 1)) =
      toK L (n + r) γ • ((toK L (n + r)).comp f h • G⁻¹) := by
    intro h
    rw [smul_eq_mul, smul_eq_mul, MonoidHom.comp_apply, hf, hγ, mul_one, map_mul]
    group
  have hL : ev H.subtype (fun y => F fun j => q * toK L (n + r)
      (c * stab (𝓞 L) n (n + r) (Nat.le_add_right n r) (y j))) 1 w =
      ev ((toK L (n + r)).comp f) F G⁻¹ w := by
    unfold ev
    refine Finsupp.sum_congr fun x _ => ?_
    congr 1
    rw [← hF γ (fun j => (toK L (n + r)).comp f (Fin.partialProd x j) • G⁻¹)]
    exact congrArg F (funext fun j => key (Fin.partialProd x j))
  have hR : ev H.subtype (fun y => F fun j => toK L (n + r)
      (stab (𝓞 L) n (n + r) (Nat.le_add_right n r) (y j))) 1 w =
      ev (toK L (n + r)) F 1 (cmap ((stab (𝓞 L) n (n + r) (Nat.le_add_right n r)).comp H.subtype) (k + 1) w) := by
    rw [ev_cmap]
    unfold ev
    refine Finsupp.sum_congr fun x _ => ?_
    simp only [MonoidHom.comp_apply, smul_eq_mul, mul_one]
  have hE1 := hEv H (GK L (n + r)) (GK L (n + r)) ((toK L (n + r)).comp f) k F (fun g y => hF (f g) y) hdF
  have hE2 := hEv (Gm L (n + r)) (GK L (n + r)) (GK L (n + r)) (toK L (n + r)) k F hF hdF
  have hbd := hAff L hC k hk n r H f H.subtype hblock w hw
  rw [hL, hR, hE1.2 G⁻¹ 1 w hw, ← ev_cmap]
  have h0 := hE2.1 1 _ hbd
  rw [ev_sub] at h0
  linarith
end PositivityTheory.KB.AffineStabilizerVanishing
