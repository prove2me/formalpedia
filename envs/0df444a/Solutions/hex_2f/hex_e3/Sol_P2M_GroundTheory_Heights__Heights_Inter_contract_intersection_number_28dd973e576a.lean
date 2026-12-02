-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_contract_intersection_number_28dd973e576a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:07.296626+00:00
-- url     : https://prove2.me/submissions/42616c10-be6e-43c9-86f9-d135aed2f3af

import Mathlib
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_61.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherTail
import Definitions.hex_64.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogFirstCoordinate
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Theorems.hex_38.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_isSmoothHerm_6e095cc736f9
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06
import Theorems.hex_de.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_Inter_isMultiHomog_prod_X_pow_104a77d0415d
import Theorems.hex_a1.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Inter_krullDim_quot_add_one_le_e3d9e5ecaaa0
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isPullHerm_pullHerm_924295e2684a
import Theorems.hex_0e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AI_I2_recR_eq
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith
import Theorems.hex_ee.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_sqMetric
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution (hIm : ImageArithStatement) (hF : pointForm_holds.Statement) (hV : ProjectivePointVertical.Statement)
    (I : AllFam) (hI : I.IsFamily) {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {κ : K → K'}
    {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : IsBlockMap κ v) :
    ∀ (n : ℕ) (P' : Ideal (MRing ι')) (d : ℕ) (L : Fin n → HermLine ι) (L' : Fin n → HermLine ι'),
      IsArithVar P' n → IsArithVar (imageZ v P') d → d < n → (∀ j, IsSmoothHerm (L j)) →
      (∀ j, IsPullHerm κ v (L j) (L' j)) → I K' ι' P' n L' = 0 := by
  intro n
  induction n with
  | zero => intro _ d _ _ _ _ h; omega
  | succ n ih =>
    intro P' d L L' hP' hQ hdn hL hLL
    classical
    have hL' : ∀ j, IsSmoothHerm (L' j) := fun j => IsPullHerm.isSmoothHerm hv (hLL j) (hL j)
    have hL0 : ∀ j, IsSmoothHerm (Fin.init L j) := fun j => hL _
    have hL0' : ∀ j, IsSmoothHerm (Fin.init L' j) := fun j => hL' _
    have hLL0 : ∀ j, IsPullHerm κ v (Fin.init L j) (Fin.init L' j) := fun j => hLL _
    have hQp : (imageZ v P').IsPrime := hQ.2.1.1

    have key : ∀ (B : HermLine ι) (B' : HermLine ι'), IsSmoothHerm B' → IsPullHerm κ v B B' →
        (∀ k, 0 ≤ B.a k) → I K' ι' P' (n + 1) (Fin.snoc (Fin.init L') B') = 0 := by
      intro B B' hB' hBB hBa
      choose i hi using hQ.2.1.2.2
      let b : K → ℕ := fun k => (B.a k).toNat
      let t : MRing ι := ∏ k, X ⟨k, i k⟩ ^ b k
      have ht : t ∉ imageZ v P' := by
        intro h
        obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQp)).1 h
        exact hi k (hQp.mem_of_pow_mem _ hk)
      have htm : IsMultiHomog t b := by
        convert isMultiHomog_prod_X_pow (fun k => (⟨k, i k⟩ : Σ k, ι k)) b using 1
        funext k
        simp [Finset.sum_filter]
      let s : MRing ι' := rename v t
      have hs : s ∉ P' := ht
      let b' : K' → ℕ := fun k' => ∑ k ∈ Finset.univ.filter (fun k => κ k = k'), b k
      have hsm : IsMultiHomog s b' := by
        have e : s = ∏ k, X (v ⟨k, i k⟩) ^ b k := by simp [s, t, map_prod]
        rw [e]
        convert isMultiHomog_prod_X_pow (fun k => v ⟨k, i k⟩) b using 1
        funext k'
        simp only [hv.2.2.1, b']
      have hBa' : ∀ k', B'.a k' = b' k' := by
        intro k'
        rw [hBB.1]
        by_cases hk : ∃ k, κ k = k'
        · obtain ⟨k0, rfl⟩ := hk
          have hf : Finset.univ.filter (fun k => κ k = κ k0) = {k0} := by
            ext k
            simp [hv.1.eq_iff]
          simp only [b', hf, Finset.sum_singleton, pullDeg, hv.1.extend_apply, b]
          exact (Int.toNat_of_nonneg (hBa k0)).symm
        · have hf : Finset.univ.filter (fun k => κ k = k') = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact fun h => hk ⟨k, h⟩
          simp only [b', hf, Finset.sum_empty, pullDeg, Function.extend_apply' _ _ _ hk]
          rfl
      have hsec : IsSectionOn P' B' s := ⟨b', hBa', hsm, hs⟩
      rw [(hI K' ι').2.2 P' n (Fin.init L') B' s b' hP' hL0' hB' hBa' hsm hs, recR_eq]
      have h1 : arInt P' s B' (Fin.init L') = 0 :=
        hF K ι K' ι' κ v P' d n (Fin.init L) (Fin.init L') (logNorm B' s) hv hP' hQ hdn hL0 hLL0
      have h2 : cycR (I K' ι') P' (Fin.init L') s = vertR P' (Fin.init L') s := by
        unfold cycR vertR
        refine finsum_mem_congr rfl fun W hW => ?_
        split_ifs with hH
        · have hWn : IsArithVar W n := (divSuppArith K' ι' P' n B' s W hP' hsec hW).1 hH
          obtain ⟨dW, -, hQW⟩ := hIm K ι K' ι' κ v W n hQ.1 hv hWn
          have hPW : P' ≤ W := le_sup_left.trans hW.1.1.2
          have hsW : s ∈ W := hW.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
          have hdim := krullDim_quot_add_one_le (Q := imageZ v P') (Q₂ := imageZ v W) (Ideal.comap_mono hPW)
            (show t ∈ imageZ v W from hsW) ht
          rw [hQW.2.2.2, hQ.2.2.2] at hdim
          have hlt : dW + Fintype.card K + 1 ≤ d + Fintype.card K := by exact_mod_cast hdim
          rw [ih W dW (Fin.init L) (Fin.init L') hWn hQW (by omega) hL0 hLL0]
        · rfl
      rw [h1, h2, hV K ι K' ι' κ v P' d n (Fin.init L) (Fin.init L') t b hv hP' hQ hdn hLL0 htm ht,
        sub_zero]

    let A := L (Fin.last n)
    let A' := L' (Fin.last n)
    let M : HermLine ι := HermLine.sqMetric fun k => (-(A.a k)).toNat
    let M' := IndefiniteRowSideFullHecke.Inter.pullHerm hv M
    have hM : IsSmoothHerm M := isSmoothHerm_sqMetric _
    have hMM : IsPullHerm κ v M M' := IndefiniteRowSideFullHecke.Inter.isPullHerm_pullHerm hv M
    have hM' : IsSmoothHerm M' := IsPullHerm.isSmoothHerm hv hMM hM
    have hA' : IsSmoothHerm A' := hL' _
    have hadd := (hI K' ι').2.1 P' n (Fin.init L') A' M' hP' hL0' hA' hM'
    have h3 := key (A.tensor M) (A'.tensor M') (isSmoothHerm_tensor hA' hM')
      (IsPullHerm.tensor (hLL _) hMM) fun k => by
        show 0 ≤ A.a k + ((-(A.a k)).toNat : ℤ)
        omega
    have h4 := key M M' hM' hMM fun k => by
      show (0 : ℤ) ≤ ((-(A.a k)).toNat : ℤ)
      omega
    have e : L' = Fin.snoc (Fin.init L') A' := (Fin.snoc_init_self L').symm
    rw [e]
    linarith
end GroundTheory.Heights₂.Heights.Inter
