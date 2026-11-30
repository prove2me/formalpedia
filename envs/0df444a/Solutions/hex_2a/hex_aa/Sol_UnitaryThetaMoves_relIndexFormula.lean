-- Prove2me | solution 1 for UnitaryThetaMoves.relIndexFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:47:19.554801+00:00
-- url     : https://prove2.me/submissions/0472342f-132f-437b-ae4f-128bf099d8db

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Theorems.hex_d6.hex_18.Thm_UnitaryThetaMoves_zpow_eq_unit
import Theorems.hex_13.hex_5d.Thm_UnitaryThetaMoves_movHom_inv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
section Val
variable {V : Type*} [Fintype V]
end Val
section Index
end Index
section IdxProof
end IdxProof
section IdxMain
open scoped Matrix
private theorem zpow_identity_aux_lemma {K : Type*} [Field K] (x y z : K) (hx : x ≠ 0) (N N' : ℕ) (a a' : ℤ) :
    ((x ^ a' * z)⁻¹) ^ N * (x ^ a * y) ^ N' = x ^ ((N' : ℤ) * a - (N : ℤ) * a') * (y ^ N' * z⁻¹ ^ N) := by
  have h1 : x ^ ((N' : ℤ) * a) = (x ^ a) ^ N' := by rw [mul_comm, zpow_mul, zpow_natCast]
  have h2 : x ^ ((N : ℤ) * a') = (x ^ a') ^ N := by rw [mul_comm, zpow_mul, zpow_natCast]
  rw [zpow_sub₀ hx, h1, h2]
  first
  | ring
  | (field_simp
     ring)
end IdxMain
section Model
variable {F M : Type*} [AddCommGroup F] [Module C F] [AddCommGroup M] [Module C M]
end Model
section Assembled
end Assembled
end UnitaryThetaMoves
end
end

set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
open scoped Matrix
namespace UnitaryThetaMoves
theorem _root_.solution : RelIndexFormula := by
  unfold RelIndexFormula
  intro O K _ _ _ _ _ _ ϖ hϖ Q hQ N N' k k' a a' w w' hdk hdk' hle
  have hmem : ∀ y : Matrix (Fin N') (Fin N) K, y ∈ matLat O K N N' ↔
      ∀ i j, y i j ∈ (algebraMap O K).range := fun y => Iff.rfl
  have hTT₀ : ∀ x, movHom K k⁻¹ k'⁻¹ (movHom K k k' x) = x := movHom_inv_apply k k'
  have hT₀T : ∀ x, movHom K k k' (movHom K k⁻¹ k'⁻¹ x) = x := by
    intro x
    simpa only [inv_inv] using movHom_inv_apply k⁻¹ k'⁻¹ x
  have hTL : ∀ y ∈ matLat O K N N', movHom K k⁻¹ k'⁻¹ y ∈ matLat O K N N' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 (hle hy)
    rwa [hTT₀]
  have hent : ∀ (i p : Fin N') (j q : Fin N), ∃ z : O, algebraMap O K z =
      ((k'⁻¹ : GL (Fin N') K) : Matrix (Fin N') (Fin N') K) i p * (k : Matrix (Fin N) (Fin N) K) q j := by
    intro i p j q
    have hE : (Matrix.of fun (r : Fin N') (c : Fin N) => if r = p then (if c = q then (1 : K) else 0) else 0) ∈
        matLat O K N N' := by
      refine (hmem _).2 fun r c => ?_
      rw [Matrix.of_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
      · exact Subring.zero_mem _
    obtain ⟨z, hz⟩ := RingHom.mem_range.1 ((hmem _).1 (hTL _ hE) i j)
    refine ⟨z, hz.trans ?_⟩
    first
    | (simp only [movHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, inv_inv, Matrix.mul_apply, Matrix.of_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]; done)
    | (simp only [movHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, inv_inv, Matrix.mul_apply, Matrix.of_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
        if_true]; done)
    | (simp [movHom, Matrix.mul_apply, mul_ite, ite_mul]; done)
  choose D hD using hent
  obtain ⟨Mat, hMat⟩ : ∃ Mat : Matrix (Fin N' × Fin N) (Fin N' × Fin N) O, ∀ i j p q,
      algebraMap O K (Mat (i, j) (p, q)) =
        ((k'⁻¹ : GL (Fin N') K) : Matrix (Fin N') (Fin N') K) i p * (k : Matrix (Fin N) (Fin N) K) q j :=
    ⟨Matrix.of fun r c => D r.1 c.1 r.2 c.2, fun i j p q => hD i p j q⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin N' × Fin N → O) →+ Matrix (Fin N') (Fin N) K,
      ∀ x i j, Φ x i j = algebraMap O K (x (i, j)) :=
    ⟨{ toFun := fun x => Matrix.of fun i j => algebraMap O K (x (i, j))
       map_zero' := by ext i j; simp
       map_add' := fun x y => by ext i j; simp }, fun x i j => rfl⟩
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    funext r
    obtain ⟨i, j⟩ := r
    have h : Φ x i j = Φ y i j := by rw [hxy]
    rw [hΦ, hΦ] at h
    exact IsFractionRing.injective O K h
  have hrange : Φ.range = matLat O K N N' := by
    ext y
    rw [AddMonoidHom.mem_range, hmem]
    constructor
    · rintro ⟨x, rfl⟩ i j
      rw [hΦ]
      exact RingHom.mem_range.2 ⟨x (i, j), rfl⟩
    · intro hy
      have hy' : ∀ i j, ∃ z, algebraMap O K z = y i j := fun i j => RingHom.mem_range.1 (hy i j)
      choose f hf using hy'
      refine ⟨fun r => f r.1 r.2, ?_⟩
      ext i j
      rw [hΦ]
      exact hf i j
  have hcomm : ∀ x, Φ (Matrix.toLin' Mat x) = movHom K k⁻¹ k'⁻¹ (Φ x) := by
    intro x
    ext i j
    calc Φ (Matrix.toLin' Mat x) i j
        = ∑ m : Fin N', ∑ l : Fin N, ((k'⁻¹ : GL (Fin N') K) : Matrix (Fin N') (Fin N') K) i m *
            (k : Matrix (Fin N) (Fin N) K) l j * algebraMap O K (x (m, l)) := by
          rw [hΦ, Matrix.toLin'_apply]
          first
          | (simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, map_mul, hMat]; done)
          | (simp only [Matrix.mulVec, Matrix.dotProduct, Fintype.sum_prod_type, map_sum, map_mul, hMat]; done)
          | (simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, hMat]; done)
      _ = ∑ l : Fin N, (∑ m : Fin N', ((k'⁻¹ : GL (Fin N') K) : Matrix (Fin N') (Fin N') K) i m * Φ x m l) *
            (k : Matrix (Fin N) (Fin N) K) l j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hΦ]
          ring
      _ = movHom K k⁻¹ k'⁻¹ (Φ x) i j := by
          first
          | (simp only [movHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, inv_inv, Matrix.mul_apply]; done)
          | rfl
  have hsub : ((matLat O K N N').comap (movHom K k k')).comap Φ =
      (LinearMap.range (Matrix.toLin' Mat)).toAddSubgroup := by
    ext x
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    constructor
    · intro hx
      rw [← hrange] at hx
      obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 hx
      refine ⟨y, hΦinj ?_⟩
      rw [hcomm, hy, hTT₀]
    · rintro ⟨y, rfl⟩
      rw [hcomm, hT₀T, ← hrange]
      exact AddMonoidHom.mem_range.2 ⟨y, rfl⟩
  have hidx : ((matLat O K N N').comap (movHom K k k')).relIndex (matLat O K N N') =
      (((matLat O K N N').comap (movHom K k k')).comap Φ).index := by
    first
    | (rw [AddSubgroup.index_comap, hrange])
    | (rw [← AddSubgroup.relIndex_top_right, AddSubgroup.relIndex_comap, ← AddMonoidHom.range_eq_map, hrange])
  have hrc : (matLat O K N N').relIndex ((matLat O K N N').map (movHom K k k')) =
      ((matLat O K N N').comap (movHom K k k')).relIndex (matLat O K N N') := by
    first
    | exact (AddSubgroup.relIndex_comap _ _).symm
    | rw [AddSubgroup.relIndex_comap]
  have hmapMat : (algebraMap O K).mapMatrix Mat = Matrix.kroneckerMap (· * ·)
      ((k'⁻¹ : GL (Fin N') K) : Matrix (Fin N') (Fin N') K) (k : Matrix (Fin N) (Fin N) K).transpose := by
    ext ⟨i, j⟩ ⟨p, q⟩
    first
    | (rw [RingHom.mapMatrix_apply, Matrix.map_apply, hMat, Matrix.kroneckerMap_apply, Matrix.transpose_apply]; done)
    | (simp [hMat, Matrix.kroneckerMap_apply]; done)
  have hdetA : ((k'⁻¹ : GL (Fin N') K) : Matrix (Fin N') (Fin N') K).det =
      ((k' : Matrix (Fin N') (Fin N') K).det)⁻¹ := by
    first
    | exact eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one])
    | rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    | simp
  have hπ : algebraMap O K ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hϖ.ne_zero
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Oˣ, algebraMap O K (u₀ : O) =
      algebraMap O K (w : O) ^ N' * (algebraMap O K (w' : O))⁻¹ ^ N :=
    ⟨w ^ N' * w'⁻¹ ^ N, by simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_units_inv]⟩
  have hdetK : algebraMap O K Mat.det =
      algebraMap O K ϖ ^ ((N' : ℤ) * a - (N : ℤ) * a') * algebraMap O K (u₀ : O) := by
    rw [hu₀, RingHom.map_det, hmapMat, Matrix.det_kronecker, Matrix.det_transpose, hdetA, hdk, hdk']
    simp only [Fintype.card_fin]
    exact zpow_identity_aux_lemma _ _ _ hπ N N' a a'
  have hU0 : algebraMap O K (u₀ : O) ≠ 0 := (u₀.isUnit.map (algebraMap O K)).ne_zero
  have hd0 : Mat.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdetK
    exact mul_ne_zero (zpow_ne_zero _ hπ) hU0 hdetK.symm
  obtain ⟨m, v, hdv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hϖ
  have hV : algebraMap O K (v : O) ≠ 0 := (v.isUnit.map (algebraMap O K)).ne_zero
  have h' : algebraMap O K (v : O) * algebraMap O K ϖ ^ m =
      algebraMap O K ϖ ^ ((N' : ℤ) * a - (N : ℤ) * a') * algebraMap O K (u₀ : O) := by
    rw [← hdetK, hdv, map_mul, map_pow]
  have hm : algebraMap O K ϖ ^ m =
      (algebraMap O K (v : O))⁻¹ * (algebraMap O K (v : O) * algebraMap O K ϖ ^ m) := by
    rw [← mul_assoc, inv_mul_cancel₀ hV, one_mul]
  have hkey : algebraMap O K ϖ ^ ((m : ℤ) - ((N' : ℤ) * a - (N : ℤ) * a')) =
      algebraMap O K ((u₀ * v⁻¹ : Oˣ) : O) := by
    rw [zpow_sub₀ hπ, zpow_natCast, Units.val_mul, map_mul, map_units_inv, div_eq_iff (zpow_ne_zero _ hπ), hm, h']
    ring
  have hm0 := zpow_eq_unit ϖ hϖ _ _ hkey
  have he : (N' : ℤ) * a - (N : ℤ) * a' = m := by linarith
  have hc := card_quot_range_toLin' ϖ hϖ Mat m v (by rw [hdv, mul_comm])
  refine ⟨by rw [he]; omega, ?_⟩
  have htoNat : ((N' : ℤ) * a - (N : ℤ) * a').toNat = m := by rw [he]; simp
  rw [htoNat, ← hQ, ← hc, show movLat O K k k' =
    (matLat O K N N').map (movHom K k k') from rfl, hrc, hidx, hsub]
  first
  | rfl
  | exact AddSubgroup.index_eq_card _
end UnitaryThetaMoves
