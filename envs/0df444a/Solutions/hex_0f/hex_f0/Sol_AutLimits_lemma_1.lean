-- Prove2me | solution 1 for AutLimits.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:50:23.831386+00:00
-- url     : https://prove2.me/submissions/26b63718-e5d0-4ec9-949c-0b42271edb2c

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_0ff0dced

variable {k : ℕ}

lemma zmod2_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

lemma add_self_mat {n : Type*} (X : Matrix n n (ZMod 2)) : X + X = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact CharTwo.add_self_eq_zero (X i j)

lemma sub_eq_add_mat {n : Type*} (X Y : Matrix n n (ZMod 2)) : X - Y = X + Y := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply]
  exact CharTwo.sub_eq_add (X i j) (Y i j)

/-- Coordinates `S` on which restriction is a bijection `W → F₂^S`. -/
lemma exists_coord_set (W : Submodule (ZMod 2) (Fin k → ZMod 2)) :
    ∃ S : Finset (Fin k),
      (∀ y : Fin k → ZMod 2, ∃ w ∈ W, ∀ i ∈ S, w i = y i) ∧
      (∀ w ∈ W, (∀ i ∈ S, w i = 0) → w = 0) := by
  classical
  let P : Finset (Fin k) → Prop := fun S => ∀ y : Fin k → ZMod 2, ∃ w ∈ W, ∀ i ∈ S, w i = y i
  have hP0 : P ∅ := fun y => ⟨0, W.zero_mem, by simp⟩
  obtain ⟨S, hS, hmax⟩ :=
    (Finset.univ.filter P).exists_max_image Finset.card ⟨∅, by simp [hP0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  refine ⟨S, hS, ?_⟩
  intro w hw hwS
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hjS : j ∉ S := fun h => hj (hwS j h)
  have hwj : w j = 1 := zmod2_ne_zero _ hj
  have hPj : P (insert j S) := by
    intro y
    obtain ⟨w', hw', hw'S⟩ := hS y
    refine ⟨w' + (y j - w' j) • w, W.add_mem hw' (W.smul_mem _ hw), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp [hwj]
    · simp [hw'S i hi, hwS i hi]
  have := hmax _ hPj
  rw [Finset.card_insert_of_notMem hjS] at this
  omega

/-- The diagonal coordinate projection onto `S`. -/
def Ed (S : Finset (Fin k)) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  diagonal (fun i => if i ∈ S then 1 else 0)

lemma exists_proj (W : Submodule (ZMod 2) (Fin k → ZMod 2)) :
    ∃ (S : Finset (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 2)),
      M * Ed S = M ∧ Ed S * M = Ed S ∧ (∀ j, (fun i => M i j) ∈ W) ∧
      (∀ u ∈ W, M *ᵥ u = u) := by
  classical
  obtain ⟨S, hsurj, hinj⟩ := exists_coord_set W
  choose w hwW hwS using fun j : Fin k => hsurj (Pi.single j 1)
  let M : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j => if j ∈ S then w j i else 0
  have hME : M * Ed S = M := by
    ext i j
    simp only [Ed, mul_diagonal, M, Matrix.of_apply]
    split_ifs <;> simp
  have hEM : Ed S * M = Ed S := by
    ext i j
    simp only [Ed, diagonal_mul, M, Matrix.of_apply, diagonal_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [hwS j i hi, Pi.single_apply]
      by_cases hij : i = j <;> simp [hi, hij]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hij]
    · simp [hi, hj]
  have hcol : ∀ j, (fun i => M i j) ∈ W := by
    intro j
    by_cases hj : j ∈ S
    · simpa [M, hj] using hwW j
    · have h0 : (fun i => M i j) = 0 := by
        ext i
        simp [M, hj]
      rw [h0]
      exact W.zero_mem
  refine ⟨S, M, hME, hEM, hcol, ?_⟩
  intro u hu
  have hMu : M *ᵥ u ∈ W := by
    rw [mulVec_eq_sum]
    refine W.sum_mem fun j _ => ?_
    have : MulOpposite.op (u j) • Mᵀ j = u j • (fun i => M i j) := by
      ext i
      simp [mul_comm]
    rw [this]
    exact W.smul_mem _ (hcol j)
  have hS : ∀ i ∈ S, (M *ᵥ u) i = u i := by
    intro i hi
    have h1 : (Ed S *ᵥ (M *ᵥ u)) i = (Ed S *ᵥ u) i := by
      rw [mulVec_mulVec, hEM]
    simpa [Ed, mulVec_diagonal, hi] using h1
  have := hinj (M *ᵥ u - u) (W.sub_mem hMu hu) (fun i hi => by simp [hS i hi])
  exact sub_eq_zero.1 this

end P2M_0ff0dced

open P2M_0ff0dced in
theorem solution {k : ℕ} (G : Subgroup (Sp (Fin k)))
    (hG : ∀ g ∈ G, ∃ Cm Bm : Matrix (Fin k) (Fin k) (ZMod 2), Cmᵀ = Cm ∧ Bmᵀ = Bm ∧
      Cm * Bm = 0 ∧ Bm * Cm = 0 ∧ toBMat g = Matrix.fromBlocks 1 Cm Bm 1) :
    ConjLE ⊤ G (U (Fin k)) := by
  classical
  have hblk : ∀ g ∈ G, (blkC (toBMat g))ᵀ = blkC (toBMat g) ∧
      (blkB (toBMat g))ᵀ = blkB (toBMat g) ∧
      toBMat g = fromBlocks 1 (blkC (toBMat g)) (blkB (toBMat g)) 1 := by
    intro g hg
    obtain ⟨Cm, Bm, hC, hB, -, -, hg'⟩ := hG g hg
    have e1 : blkC (toBMat g) = Cm := by rw [hg']; exact toBlocks_fromBlocks₁₂ _ _ _ _
    have e2 : blkB (toBMat g) = Bm := by rw [hg']; exact toBlocks_fromBlocks₂₁ _ _ _ _
    rw [e1, e2]
    exact ⟨hC, hB, hg'⟩
  have hBC : ∀ g ∈ G, ∀ h ∈ G, blkB (toBMat h) * blkC (toBMat g) = 0 := by
    intro g hg h hh
    obtain ⟨Cm, Bm, -, -, -, -, hhg⟩ := hG (h * g) (G.mul_mem hh hg)
    have hprod : toBMat (h * g) = toBMat h * toBMat g := rfl
    rw [hprod, (hblk h hh).2.2, (hblk g hg).2.2, fromBlocks_multiply] at hhg
    obtain ⟨-, -, -, h4⟩ := fromBlocks_inj.1 hhg
    simpa using h4
  let W : Submodule (ZMod 2) (Fin k → ZMod 2) :=
    { carrier := {x | ∀ h ∈ G, blkB (toBMat h) *ᵥ x = 0}
      add_mem' := fun {a b} ha hb h hh => by
        simp only [Set.mem_ofPred_eq] at ha hb
        simp [mulVec_add, ha h hh, hb h hh]
      zero_mem' := fun h hh => by simp
      smul_mem' := fun c x hx h hh => by
        simp only [Set.mem_ofPred_eq] at hx
        simp [mulVec_smul, hx h hh] }
  obtain ⟨S, M, hME, hEM, hcol, hfix⟩ := exists_proj W
  set E := Ed S with hE
  have hEt : Eᵀ = E := by simp [hE, Ed]
  have hEE : E * E = E := by
    ext i j
    simp only [hE, Ed, diagonal_mul_diagonal, diagonal_apply]
    split_ifs <;> simp
  have hMM : M * M = M := by
    calc M * M = (M * E) * M := by rw [hME]
      _ = M * (E * M) := by rw [Matrix.mul_assoc]
      _ = M * E := by rw [hEM]
      _ = M := hME
  have hEMt : E * Mᵀ = Mᵀ := by
    have := congrArg Matrix.transpose hME
    rwa [transpose_mul, hEt] at this
  let T : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) := fromBlocks (1 - E) M E (1 + Mᵀ)
  have hT : T ∈ symplecticGroup (Fin k) (ZMod 2) := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [transpose_sub, transpose_one, hEt, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hEE]
    · rw [transpose_add, transpose_one, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, ← transpose_mul, hMM, add_self_mat, add_self_mat]
    · calc (1 - E)ᵀ * (1 + Mᵀ) - Eᵀ * M = (1 - E) * (1 + Mᵀ) - E * M := by
            rw [transpose_sub, transpose_one, hEt]
        _ = 1 + Mᵀ - E - E * Mᵀ - E * M := by noncomm_ring
        _ = 1 + Mᵀ - E - Mᵀ - E := by rw [hEMt, hEM]
        _ = 1 - (E + E) := by abel
        _ = 1 := by rw [add_self_mat, sub_zero]
  let Tsp : Sp (Fin k) := ⟨T, hT⟩
  have hkey : ∀ g ∈ G, ∀ v ∈ Zlag (Fin k), g • (Tsp • v) = Tsp • v := by
    intro g hg v hv
    obtain ⟨hCs, hBs, hgb⟩ := hblk g hg
    set Cg := blkC (toBMat g) with hCg
    set Bg := blkB (toBMat g) with hBg
    have hBgM : Bg * M = 0 := by
      ext i j
      have := congrFun (hcol j g hg) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hMC : M * Cg = Cg := by
      ext i j
      have hmem : (fun l => Cg l j) ∈ W := by
        intro h hh
        ext l
        have := congrFun (congrFun (hBC g hg h hh) l) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      have := congrFun (hfix _ hmem) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hCM : Cg * (1 + Mᵀ) = 0 := by
      rw [Matrix.mul_add, Matrix.mul_one]
      have : Cg * Mᵀ = Cg := by
        rw [← hCs, ← transpose_mul, hMC]
      rw [this, add_self_mat]
    have hv0 : (fun i => v (Sum.inl i)) = 0 := funext hv
    show toBMat g *ᵥ (T *ᵥ v) = T *ᵥ v
    rw [hgb]
    simp only [T, fromBlocks_mulVec]
    have e1 : v ∘ Sum.inl = 0 := hv0
    rw [e1]
    simp only [mulVec_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec]
    congr 1
    · rw [mulVec_mulVec, hCM, zero_mulVec, add_zero]
    · rw [mulVec_mulVec, hBgM, zero_mulVec, zero_add]
  refine ⟨Tsp⁻¹, Subgroup.mem_top _, ?_⟩
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hx
  show _ ∈ fixingSubgroup (Sp (Fin k)) (Zlag (Fin k))
  rw [mem_fixingSubgroup_iff]
  intro v hv
  rw [MulAut.smul_def, MulAut.conj_apply, inv_inv, mul_smul, mul_smul, hkey g hg v hv,
    inv_smul_smul]
