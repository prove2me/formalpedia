-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:00:45.112383+00:00
-- url     : https://prove2.me/submissions/9e293eea-b289-468a-83b6-58b79a893f17

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Theorems.hex_4a.hex_72.Thm_PositivityTheory_Xgn_TestGroupPoint_val_le_of_mem
import Theorems.hex_75.hex_ac.Thm_PositivityTheory_Xgn_TestGroupPoint_exists_lin
import Theorems.hex_93.hex_3a.Thm_PositivityTheory_Xgn_TestGroupPoint_tl_est
import Theorems.hex_1d.hex_fd.Thm_PositivityTheory_Xgn_TestGroupPoint_slice
import Theorems.hex_44.hex_c5.Thm_PositivityTheory_Xgn_TestGroupPoint_det_val
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_00.hex_f2.Thm_P2M_ReciprocityTheory_PGsh_Up_hasLen_coker_det__d6b912bda411
import Theorems.hex_fc.hex_77.Thm_PositivityTheory_HtPt_Ra_charmem
import Theorems.hex_21.hex_fc.Thm_PositivityTheory_HtPt_Ra_mem_pInt_iff
import Theorems.hex_de.hex_fa.Thm_PositivityTheory_HtPt_Ra_tl_mem_order
import Theorems.hex_5e.hex_c9.Thm_PositivityTheory_HtPt_Ra_val_prim
import Theorems.hex_d8.hex_4e.Thm_PositivityTheory_HtPt_Ra_val_prim_lt
import Theorems.hex_a4.hex_97.Thm_PositivityTheory_HtPt_Ra_val_prim_pos
import Theorems.hex_b5.hex_94.Thm_PositivityTheory_HtPt_Ra_val_prim_pow_lt
import Theorems.hex_f0.hex_0a.Thm_PositivityTheory_HtPt_Ra_val_tl_prim
import Theorems.hex_c0.hex_e8.Thm_PositivityTheory_HtPt_Rh_afquot
import Theorems.hex_b6.hex_3d.Thm_PositivityTheory_HtPt_Rh_len_eq
import Theorems.hex_c4.hex_52.Thm_PositivityTheory_Xgn_TestGroupPoint_der_tl
import Theorems.hex_8c.hex_25.Thm_PositivityTheory_Xgn_TestGroupPoint_small_gen
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_a6.hex_c3.Thm_ReciprocityTheory_PGsh_Up_hasLen_of_equiv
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hv : v.Integers R) (hp : v (p : C) < 1) (hp2 : p ≠ 2) (AA : HopfOrder (C := C) R (I → ZMod p))
    {g : ℕ} (hcard : Fintype.card I = g + g)
    {cA cN : NNReal} (hA : HasLen v R (AFQuot p AA.carrier) cA) (hN : HasColen R v AA.carrier cN)
    (heq : cA ^ (Fintype.card (I → ZMod p) * (p - 1)) = cN ^ 2) (hcA : cA ^ (p - 1) ≤ v (p : C) ^ g)
    {ζ : C} (hζ : IsPrimitiveRoot ζ p) (ε : Matrix I I (ZMod p))
    (hK : (fun z : (I → ZMod p) × (I → ZMod p) => ζ ^ (z.1 ⬝ᵥ ε *ᵥ z.2).val) ∈ tens AA.carrier AA.carrier)
    (Dv : AA.carrier →ₗ[R] (Fin g → R ⧸ Ideal.span {(p : R)})) (hD : IsDerAt0 _ Dv) (hsurj : Function.Surjective Dv)
    (Hm : Matrix (Fin g) I R) (Eg Ei : Matrix I I R)
    (hEt : Egᵀ = -Eg) (hEi : Ei * Eg = 1) (hiso : Hm * Ei * Hmᵀ = 0)
    (hE : ∀ m m', Eg m m' - ((ε m m').val : R) ∈ Ideal.span {(p : R)})
    (hχ : ∀ (x : I → ZMod p) (f : AA.carrier), (∀ z, f.1 z = ζ ^ (x ⬝ᵥ ε *ᵥ z).val) →
      Dv f = fun k => Ideal.Quotient.mk _ (∑ m, Hm k m * ((x m).val : R))) :
    ∃ c : R, v (algebraMap R C c) ^ (p - 1) = v (p : C) ∧ (∀ l, c • l ∈ afLat p AA.carrier) ∧
      (∀ k, Hm k ∈ afLat p AA.carrier) ∧
      (∀ y, y ᵥ* Eg ∈ afLat p AA.carrier → ∃ u, Hm *ᵥ y = c • u) ∧
      (∀ u : Fin g → R, ∃ (y : I → R) (u' : Fin g → R), y ᵥ* Eg ∈ afLat p AA.carrier ∧ Hm *ᵥ y = c • u + (p : R) • u') ∧
      ∀ u : Fin g → R, ∃ x : I → C, (∀ l ∈ afLat p AA.carrier, v (∑ j, algebraMap R C (l j) * x j) ≤ 1) ∧
        Hm.map (algebraMap R C) *ᵥ x = fun k => algebraMap R C (u k) := by
  have hpp : p.Prime := Fact.out
  have hp3 : 1 < p - 1 := by have := hpp.two_le; omega
  have hε := val_tl_prim v p hp hζ
  obtain ⟨c, hc⟩ := hv.exists_of_le_one (r := tl p ζ) (hε.le.trans (val_prim_lt v p hp hζ).le)
  have hvc : v (algebraMap R C c) = v (ζ - 1) := by rw [hc, hε]
  have hc0 : v (algebraMap R C c) ≠ 0 := by rw [hvc]; exact (val_prim_pos v p hζ).ne'
  have hpc : v (algebraMap R C (p : R)) < v (algebraMap R C c) := by
    rw [map_natCast, hvc, ← val_prim v p hζ]
    exact val_prim_pow_lt v p hp hζ _ hp3
  obtain ⟨s, hs⟩ := hv.dvd_of_le hpc.le
  have hs1 : v (algebraMap R C s) < 1 := by
    rw [hs, map_mul, map_mul] at hpc
    exact lt_one_of_mul_lt_right hpc
  have hW : ∀ w : Fin g → R ⧸ Ideal.span {(p : R)}, (p : R) • w = 0 := fun w => funext fun k => by
    rw [Pi.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul, Pi.zero_apply]
  obtain ⟨X, hX, hgen, hsmall⟩ := small_gen hv hp AA hA hN heq hD hW (val_prim v p hζ)
  have hsl := fun k : Fin g => slice AA.le_int Ideal.Quotient.mk_surjective ((LinearMap.proj k) ∘ₗ Dv) hK
  simp only [Ideal.Quotient.algebraMap_eq] at hsl
  have hch : ∀ m, (fun z => ζ ^ ((ε *ᵥ z) m).val) ∈ AA.carrier := fun m =>
    charmem p C v R hv hp _ AA ((AddChar.zmodChar p hζ.pow_eq_one).compAddMonoidHom
      ((LinearMap.proj m) ∘ₗ ε.mulVecLin).toAddMonoidHom)
  let T : (I → R) → AA.carrier := fun y => ∑ m, y m • ⟨_, tl_mem_order hv p hp AA (hch m)⟩
  have hT : ∀ y z, (T y).1 z = ∑ m, algebraMap R C (y m) * tl p (ζ ^ ((ε *ᵥ z) m).val) := fun y z => by
    simp only [T, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
    simp only [Algebra.smul_def]
  have hDT : ∀ y, Dv (T y) = fun k => Ideal.Quotient.mk _ ((Hm *ᵥ y) k) := fun y => by
    have : ∀ m, Dv ⟨_, tl_mem_order hv p hp AA (hch m)⟩ = fun k => Ideal.Quotient.mk _ (Hm k m) := fun m => by
      rw [der_tl hv hp hD hW ⟨_, hch m⟩ (by simp), hχ (Pi.single m 1) _ (fun z => by simp)]
      funext k
      rw [Finset.sum_eq_single m (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp [ZMod.val_one]
    funext k
    simp only [T, map_sum, map_smul, this, Finset.sum_apply, Pi.smul_apply]
    simp only [Matrix.mulVec, dotProduct, map_mul, map_sum, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm]
  have hF1 : ∀ (y : I → R) (f : AA.carrier),
      (∀ x, f.1 x - algebraMap R C (∑ i, (y ᵥ* Eg) i * ((x i).val : R)) ∈ pInt (C := C) R p) →
      (fun k => Ideal.Quotient.mk _ ((Hm *ᵥ y) k)) = c • Dv f := fun y f hf => by
    rw [← hDT, ← map_smul, ← sub_eq_zero, ← map_sub]
    refine hsmall _ fun z => ?_
    have e : (T y - c • f).1 z = (∑ m, algebraMap R C (y m) * tl p (ζ ^ ((ε *ᵥ z) m).val) -
        algebraMap R C c * algebraMap R C (∑ i, (y ᵥ* Eg) i * ((z i).val : R))) -
        algebraMap R C c * (f.1 z - algebraMap R C (∑ i, (y ᵥ* Eg) i * ((z i).val : R))) := by
      rw [← hT, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
      ring
    rw [e]
    refine v.map_sub_le (tl_est hv hp hζ hc ε Eg hE y z) ?_
    rw [map_mul, hvc]
    exact mul_le_mul_right ((mem_pInt_iff hv p _).1 (hf z)) _
  have hyl : ∀ l : I → R, (l ᵥ* Ei) ᵥ* Eg = l := fun l => by rw [Matrix.vecMul_vecMul, hEi, Matrix.vecMul_one]
  have C1 : ∀ k, Hm k ∈ afLat p AA.carrier := fun k => by
    obtain ⟨f, hf, h⟩ := hsl k
    refine ⟨f, hf, fun x => ?_⟩
    obtain ⟨hx, r, e1, e2⟩ := h x
    rw [LinearMap.comp_apply, hχ x _ fun _ => rfl, LinearMap.proj_apply, eq_comm, Ideal.Quotient.eq] at e2
    rw [← e1, ← map_sub, mem_pInt_iff hv]
    exact val_le_of_mem hv e2
  have C3 : ∀ u : Fin g → R, ∃ (y : I → R) (u' : Fin g → R), y ᵥ* Eg ∈ afLat p AA.carrier ∧
      Hm *ᵥ y = c • u + (p : R) • u' := fun u => by
    choose l hl using fun j => exists_lin AA.le_int (hX j)
    obtain ⟨f, hf⟩ := hsurj fun k => Ideal.Quotient.mk _ (u k)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hgen f)
    have h1 : ∀ x, (∑ j, a j • X j).1 x - algebraMap R C (∑ i, (((∑ j, a j • l j) ᵥ* Ei) ᵥ* Eg) i * ((x i).val : R)) ∈
        pInt (C := C) R p := fun x => by
      rw [hyl]
      convert Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => Submodule.smul_mem _ (a j) (hl j x) using 1
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_sub,
        Finset.sum_sub_distrib, smul_eq_mul]
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have h2 := hF1 _ _ h1
    rw [map_sum] at h2
    simp only [map_smul] at h2
    rw [ha, hf] at h2
    have h3 : ∀ k, ∃ b, b * (p : R) = (Hm *ᵥ ((∑ j, a j • l j) ᵥ* Ei)) k - c * u k := fun k => by
      rw [← Ideal.mem_span_singleton', ← Ideal.Quotient.eq, map_mul]
      exact congrFun h2 k
    choose u' hu' using h3
    refine ⟨_, u', ⟨_, (∑ j, a j • X j).2, h1⟩, funext fun k => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hu' k
  refine ⟨c, by rw [hvc, val_prim v p hζ], fun l => ⟨_, (T (l ᵥ* Ei)).2, fun x => ?_⟩, C1, fun y hy => ?_, C3,
    fun u => ?_⟩
  · have h := tl_est hv hp hζ hc ε Eg hE (l ᵥ* Ei) x
    rw [hyl, ← hT, ← map_mul] at h
    rw [mem_pInt_iff hv]
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_of_le_one_left zero_le (val_prim_lt v p hp hζ).le))
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · obtain ⟨f, hf, h⟩ := hy
    have h2 := hF1 y ⟨f, hf⟩ h
    have h3 : ∀ k, ∃ b, (Hm *ᵥ y) k = c * b := fun k => by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Dv ⟨f, hf⟩ k)
      have h4 := congrFun h2 k
      rw [Pi.smul_apply, ← hr, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq,
        Ideal.mem_span_singleton'] at h4
      obtain ⟨b, hb⟩ := h4
      exact ⟨r + b * s, by rw [hs] at hb; linear_combination -hb⟩
    choose u hu using h3
    exact ⟨u, funext hu⟩
  · choose y u' hy hyu using fun k : Fin g => C3 (Pi.single k 1)
    let eqv : I ≃ Fin g ⊕ Fin g := Fintype.equivOfCardEq (by simpa using hcard)
    have hdet := det_val hv eqv Hm Eg Ei hEt hEi hiso (Matrix.of y)ᵀ c s hs1 (Matrix.of u')ᵀ (by
      ext i k
      have := congrFun (hyu k) i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs] at this
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, this, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, Matrix.one_apply, Pi.single_apply]
      ring)
    rw [Matrix.transpose_transpose] at hdet
    set Φ := (Matrix.fromRows Hm (Matrix.of y * Eg)).submatrix eqv id with hΦ
    have hle : LinearMap.range Φᵀ.mulVecLin ≤ afLat p AA.carrier := by
      rintro _ ⟨a, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      change Matrix.fromRows Hm (Matrix.of y * Eg) (eqv i) ∈ _
      rcases eqv i with k | k
      · exact C1 k
      · exact hy k
    have hl1 := hasLen_coker_det' v R hv I Φᵀ
    rw [Matrix.det_transpose, hdet] at hl1
    obtain ⟨eq⟩ := PositivityTheory.HtPt.Rh.afquot p C v R hv hp I AA
    obtain ⟨h1, h2⟩ := PositivityTheory.HtPt.Rh.len_eq C v R hv I _ _ hle _ cA (pow_ne_zero _ hc0) hl1 (hasLen_of_equiv eq.symm hA)
    have h3 := h2 (le_antisymm h1 (le_of_pow_le_pow_left₀ (n := p - 1) (by omega) zero_le (by
      rw [← pow_mul, mul_comm, pow_mul, hvc, val_prim v p hζ]; exact hcA)))
    have hu : IsUnit (Φ.map (algebraMap R C)).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
      intro h0
      rw [h0, map_zero] at hdet
      exact pow_ne_zero _ hc0 hdet.symm
    let b : I → R := fun i => Sum.elim u 0 (eqv i)
    have hx : Φ.map (algebraMap R C) *ᵥ ((Φ.map (algebraMap R C))⁻¹ *ᵥ fun i => algebraMap R C (b i)) =
        fun i => algebraMap R C (b i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    refine ⟨(Φ.map (algebraMap R C))⁻¹ *ᵥ fun i => algebraMap R C (b i), fun l hl => ?_, funext fun k => ?_⟩
    rotate_left
    · have := congrFun hx (eqv.symm (Sum.inl k))
      simp only [b, Equiv.apply_symm_apply, Sum.elim_inl] at this
      rw [← this]
      generalize ((Φ.map (algebraMap R C))⁻¹ *ᵥ fun i => algebraMap R C (b i)) = x
      simp [Matrix.mulVec, dotProduct, hΦ]
    · rw [← h3] at hl
      obtain ⟨a, rfl⟩ := hl
      have : ∑ j, algebraMap R C (Φᵀ.mulVecLin a j) * ((Φ.map (algebraMap R C))⁻¹ *ᵥ fun i => algebraMap R C (b i)) j =
          algebraMap R C (a ⬝ᵥ b) := by
        generalize ((Φ.map (algebraMap R C))⁻¹ *ᵥ fun i => algebraMap R C (b i)) = x at hx ⊢
        rw [RingHom.map_dotProduct, show (algebraMap R C ∘ b) = fun i => algebraMap R C (b i) from rfl, ← hx,
          Matrix.dotProduct_mulVec, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
        simp only [RingHom.map_vecMul]
        rfl
      rw [this]
      exact hv.map_le_one _
end PositivityTheory.Xgn.TestGroupPoint
