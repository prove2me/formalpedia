-- Prove2me | Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
-- name    : Formalism_LocalToGlobal_HermitianForms_DefsSym
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:18:19.765729+00:00
-- url     : https://prove2.me/theorems/8135e99a-9f6d-5324-b0b0-2675738e0ca5
-- title:
--   Defs Sym
-- statement:
--   Definitions and structural lemmas for Defs Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DefsSym.lean

import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Forms
section Sym
variable {κ : Type} [Field κ] {n : ℕ}
def rSym (k rS : ℕ) : ℕ := k + 2 * rS + 1
def posSym (k rS x : ℕ) : ℕ := if x < k then rS + x else if x - k < rS then x - k else x
def lvSym (k rS t x : ℕ) : ℕ := if x < rSym k rS then posSym k rS x else rSym k rS + (x - rSym k rS) / t
def InJSym (k rS t : ℕ) (zl : Bool) (M : Matrix (Fin n) (Fin n) κ) : Prop :=
  (∀ x y : Fin n, lvSym k rS t y < lvSym k rS t x → M x y = 0) ∧
  (∀ x : Fin n, (x : ℕ) < rSym k rS → M x x = 1) ∧
  (∀ x y : Fin n, (x : ℕ) < k → (y : ℕ) = k + rS → M x y = 0) ∧
  (zl = true → ∀ x y : Fin n, (y : ℕ) + 1 = n →
    M x y = (if x = y then 1 else 0) ∧ M y x = (if x = y then 1 else 0))
theorem posSym_lt {k rS x : ℕ} (hx : x < rSym k rS) : posSym k rS x < rSym k rS := by
  unfold posSym rSym at *
  split_ifs <;> omega
theorem lvSym_of_lt {k rS t x : ℕ} (hx : x < rSym k rS) : lvSym k rS t x = posSym k rS x := by
  unfold lvSym
  rw [if_pos hx]
theorem lvSym_of_ge {k rS t x : ℕ} (hx : ¬ x < rSym k rS) : rSym k rS ≤ lvSym k rS t x := by
  unfold lvSym
  rw [if_neg hx]
  exact Nat.le_add_right _ _
theorem posSym_inj {k rS x z : ℕ} (hx : x < rSym k rS) (hz : z < rSym k rS) (h : posSym k rS z = posSym k rS x) : z = x := by
  unfold posSym rSym at *
  split_ifs at h <;> omega
theorem lvSym_eq {k rS t x z : ℕ} (hx : x < rSym k rS) (h : lvSym k rS t z = lvSym k rS t x) : z = x := by
  rw [lvSym_of_lt hx] at h
  by_cases hz : z < rSym k rS
  · rw [lvSym_of_lt hz] at h
    exact posSym_inj hx hz h
  · have h1 := lvSym_of_ge (t := t) hz
    have h2 := posSym_lt hx
    omega
theorem lvSym_mid {k rS t x z : ℕ} (hx : x < k) (h1 : ¬ lvSym k rS t z < lvSym k rS t x)
    (h2 : ¬ lvSym k rS t (k + rS) < lvSym k rS t z) (h3 : ¬ z < k) : z = k + rS := by
  have hxr : x < rSym k rS := by unfold rSym; omega
  have hmr : k + rS < rSym k rS := by unfold rSym; omega
  rw [lvSym_of_lt hxr] at h1
  rw [lvSym_of_lt hmr] at h2
  by_cases hz : z < rSym k rS
  · rw [lvSym_of_lt hz] at h1 h2
    unfold posSym rSym at *
    split_ifs at h1 h2 <;> omega
  · have h4 := lvSym_of_ge (t := t) hz
    have h5 := posSym_lt hmr
    omega
theorem InJSym_mul {k rS t : ℕ} {zl : Bool} {M N : Matrix (Fin n) (Fin n) κ} (hM : InJSym k rS t zl M)
    (hN : InJSym k rS t zl N) : InJSym k rS t zl (M * N) := by
  obtain ⟨hM1, hM2, hM3, hM4⟩ := hM
  obtain ⟨hN1, hN2, hN3, hN4⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : lvSym k rS t z < lvSym k rS t x
    · rw [hM1 x z hz, zero_mul]
    · rw [hN1 z y (by omega), mul_zero]
  · intro x hx
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [hM2 x hx, hN2 x hx, one_mul]
    · intro z _ hzx
      by_cases hz : lvSym k rS t z < lvSym k rS t x
      · rw [hM1 x z hz, zero_mul]
      · by_cases hz' : lvSym k rS t x < lvSym k rS t z
        · rw [hN1 z x hz', mul_zero]
        · exact absurd (Fin.ext (lvSym_eq (t := t) hx (by omega))) hzx
    · intro h
      exact absurd (Finset.mem_univ x) h
  · intro x y hx hy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : lvSym k rS t z < lvSym k rS t x
    · rw [hM1 x z hz, zero_mul]
    by_cases hz' : lvSym k rS t y < lvSym k rS t z
    · rw [hN1 z y hz', mul_zero]
    by_cases hzk : (z : ℕ) < k
    · rw [hN3 z y hzk hy, mul_zero]
    have hzy : z = y := Fin.ext (by rw [hy]; exact lvSym_mid hx hz (by rwa [← hy]) hzk)
    subst hzy
    rw [hM3 x z hx hy, zero_mul]
  · intro hzl x y hy
    have h4M := hM4 hzl
    have h4N := hN4 hzl
    constructor
    · rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [(h4N y y hy).1, if_pos rfl, mul_one, (h4M x y hy).1]
      · intro z _ hzy
        rw [(h4N z y hy).1, if_neg hzy, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ y) h
    · rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [(h4M y y hy).2, if_pos rfl, one_mul, (h4N x y hy).2]
      · intro z _ hzy
        rw [(h4M z y hy).2, if_neg hzy, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ y) h
theorem InJSym_one (k rS t : ℕ) (zl : Bool) : InJSym k rS t zl (1 : Matrix (Fin n) (Fin n) κ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have hxy : x ≠ y := by
      rintro rfl
      exact lt_irrefl _ h
    exact Matrix.one_apply_ne hxy
  · intro x _
    exact Matrix.one_apply_eq x
  · intro x y hx hy
    refine Matrix.one_apply_ne ?_
    intro h
    rw [h] at hx
    omega
  · intro _ x y _
    refine ⟨Matrix.one_apply, ?_⟩
    rw [Matrix.one_apply]
    rcases eq_or_ne x y with h | h
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
variable (κ n)
def JSymG (k rS t : ℕ) (zl : Bool) : Subgroup (GL (Fin n) κ) where
  carrier := {M | InJSym k rS t zl (M : Matrix (Fin n) (Fin n) κ) ∧
    InJSym k rS t zl ((M⁻¹ : GL (Fin n) κ) : Matrix (Fin n) (Fin n) κ)}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact InJSym_mul ha hb
    · rw [mul_inv_rev, Units.val_mul]; exact InJSym_mul hb' ha'
  one_mem' := ⟨by simpa using InJSym_one k rS t zl, by simpa using InJSym_one k rS t zl⟩
  inv_mem' := by
    rintro a ⟨h, h'⟩; exact ⟨h', by simpa using h⟩
variable {κ n}
def lamSym (ψ : AddChar κ ℂ) (χ : ℕ → MulChar κ ℂ) (k rS t nb : ℕ) (M : Matrix (Fin n) (Fin n) κ) : ℂ :=
  lamJ ψ χ (rSym k rS) t nb k M
end Sym
section Ext
def insB (k c x : ℕ) : ℕ := if x < k then x else x + c
def eBf (N k c : ℕ) (hk : k ≤ N) : Fin N ⊕ Fin c → Fin (N + c) :=
  Sum.elim (fun x => ⟨insB k c x, by have := x.isLt; unfold insB; split_ifs <;> omega⟩)
    (fun i => ⟨k + i, by have := i.isLt; omega⟩)
theorem eBf_inj (N k c : ℕ) (hk : k ≤ N) : Function.Injective (eBf N k c hk) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [eBf, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq, insB, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, Fin.ext_iff] at h ⊢ <;>
    have ha := a.isLt <;> have hb := b.isLt <;> (try split_ifs at h) <;> omega
def eB (N k c : ℕ) (hk : k ≤ N) : Fin N ⊕ Fin c ≃ Fin (N + c) :=
  Equiv.ofBijective (eBf N k c hk) ((Fintype.bijective_iff_injective_and_card _).2 ⟨eBf_inj N k c hk, by simp⟩)
variable (κ : Type) [Field κ]
def extMon (N k c : ℕ) (hk : k ≤ N) : Matrix (Fin N) (Fin N) κ →* Matrix (Fin (N + c)) (Fin (N + c)) κ where
  toFun M := Matrix.reindex (eB N k c hk) (eB N k c hk) (Matrix.fromBlocks M 0 0 1)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' M M' := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp
def HX (N k rS t c : ℕ) (hk : k ≤ N) : Subgroup (GL (Fin N) κ) :=
  (JSymG κ (N + c) k rS t false).comap (Units.map (extMon κ N k c hk))
variable {κ}
def lamX (ψ : AddChar κ ℂ) (χ : ℕ → MulChar κ ℂ) (N k rS t c nb : ℕ) (hk : k ≤ N) (M : Matrix (Fin N) (Fin N) κ) : ℂ :=
  lamSym ψ χ k rS t nb (extMon κ N k c hk M)
end Ext
end Formalism.L2.Forms


