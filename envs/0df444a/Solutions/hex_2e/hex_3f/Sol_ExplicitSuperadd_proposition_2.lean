-- Prove2me | solution 1 for ExplicitSuperadd.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:21:08.868483+00:00
-- url     : https://prove2.me/submissions/8717f590-651e-49b2-a7e0-57b93ca9c79e

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ExplicitSuperadd
open Matrix
open scoped ComplexOrder

namespace P2

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma trace_sq_herm (W : Matrix κ κ ℂ) (hW : W.IsHermitian) :
    (W * W).trace.re = ∑ I, ∑ J, ‖W I J‖ ^ 2 := by
  have hs : ∀ I J, W J I = star (W I J) := by
    intro I J
    have h := congrFun (congrFun hW.eq J) I
    rw [Matrix.conjTranspose_apply] at h
    exact h.symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
  rw [hs I J, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma Wset_finite (C1 : ℝ) : (Wset κ C1).Finite := by
  set B : ℝ := C1 * (Fintype.card κ : ℝ) ^ 2 with hB
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B ≤ (N : ℝ) := exists_nat_ge B
  set T : Set ℂ := (fun p : ℤ × ℤ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) with hT
  have hTfin : T.Finite := (Finset.finite_toSet _).image _
  have hsub : Wset κ C1 ⊆ Set.pi Set.univ (fun _ : κ => Set.pi Set.univ (fun _ : κ => T)) := by
    intro W hW
    obtain ⟨hH, hd, hint, hpos, hle⟩ := hW
    intro I _ J _
    obtain ⟨a, b, hab⟩ := hint I J
    have hnorm : ‖W I J‖ ^ 2 ≤ B := by
      rw [← hB] at hle
      rw [trace_sq_herm W hH] at hle
      have h1 : ‖W I J‖ ^ 2 ≤ ∑ J', ‖W I J'‖ ^ 2 :=
        Finset.single_le_sum (f := fun J' => ‖W I J'‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ J)
      have h2 : ∑ J', ‖W I J'‖ ^ 2 ≤ ∑ I', ∑ J', ‖W I' J'‖ ^ 2 :=
        Finset.single_le_sum (f := fun I' => ∑ J', ‖W I' J'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ I)
      linarith
    have hn2 : ‖W I J‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      rw [hab, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have ha : (a : ℝ) ^ 2 ≤ N := by nlinarith [sq_nonneg (b : ℝ)]
    have hb : (b : ℝ) ^ 2 ≤ N := by nlinarith [sq_nonneg (a : ℝ)]
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ N ∨ (N : ℝ) = 0 := by
        rcases Nat.eq_zero_or_pos N with h | h
        · right; simp [h]
        · left; exact_mod_cast h
      rcases this with h | h
      · nlinarith
      · rw [h]; norm_num
    have ha' : |a| ≤ N := by
      have : (|a| : ℝ) ≤ N := by
        have h3 : (|a| : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by rw [sq_abs]; linarith
        by_contra hc
        push_neg at hc
        nlinarith [abs_nonneg (a : ℝ), Nat.cast_nonneg (α := ℝ) N]
      exact_mod_cast this
    have hb' : |b| ≤ N := by
      have : (|b| : ℝ) ≤ N := by
        have h3 : (|b| : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by rw [sq_abs]; linarith
        by_contra hc
        push_neg at hc
        nlinarith [abs_nonneg (b : ℝ), Nat.cast_nonneg (α := ℝ) N]
      exact_mod_cast this
    refine ⟨(a, b), ?_, hab.symm⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact ⟨abs_le.mp ha', abs_le.mp hb'⟩
  exact (Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => hTfin))).subset hsub

lemma opA_herm (U : κ → Matrix ι ι ℂ) (W : Matrix κ κ ℂ) (hW : W.IsHermitian) :
    (opA U W)ᴴ = opA U W := by
  have hs : ∀ I J, star (W I J) = W J I := by
    intro I J
    have h := congrFun (congrFun hW.eq J) I
    rw [Matrix.conjTranspose_apply] at h
    exact h
  unfold opA
  rw [Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun I _ => ?_))
  by_cases h : J = I
  · subst h; simp
  · rw [if_neg (fun e => h e.symm), if_neg h, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hs]

/-- The summand of `F`. -/
noncomputable def term (U : κ → Matrix ι ι ℂ) (C2 : ℝ) (L : ℕ) (V : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  ((((C2 * (Fintype.card κ : ℝ)) : ℝ) : ℂ)⁻¹ • opA U V) ^ (2 * L)

lemma term_psd (U : κ → Matrix ι ι ℂ) (C2 : ℝ) (L : ℕ) (V : Matrix κ κ ℂ) (hV : V.IsHermitian) :
    (term U C2 L V).PosSemidef := by
  set X := (((C2 * (Fintype.card κ : ℝ)) : ℝ) : ℂ)⁻¹ • opA U V with hX
  have hXH : Xᴴ = X := by
    rw [hX, Matrix.conjTranspose_smul, opA_herm U V hV, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
  have h1 : term U C2 L V = (X ^ L)ᴴ * X ^ L := by
    rw [term, ← hX, Matrix.conjTranspose_pow, hXH, ← pow_add, two_mul]
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma Fop_eq (U : κ → Matrix ι ι ℂ) (C1 C2 : ℝ) (L : ℕ) :
    Fop U C1 C2 L = ∑ V ∈ (Wset_finite (κ := κ) C1).toFinset, term U C2 L V := by
  unfold Fop
  rw [finsum_mem_eq_finite_toFinset_sum _ (Wset_finite C1)]
  rfl

lemma Fop_psd (U : κ → Matrix ι ι ℂ) (C1 C2 : ℝ) (L : ℕ) : (Fop U C1 C2 L).PosSemidef := by
  rw [Fop_eq]
  refine Matrix.posSemidef_sum _ (fun V hV => term_psd U C2 L V ?_)
  rw [Set.Finite.mem_toFinset] at hV
  exact hV.1

lemma Fop_ge (U : κ → Matrix ι ι ℂ) (C1 C2 : ℝ) (L : ℕ) (V : Matrix κ κ ℂ) (hV : V ∈ Wset κ C1) :
    (Fop U C1 C2 L - term U C2 L V).PosSemidef := by
  rw [Fop_eq]
  have hmem : V ∈ (Wset_finite (κ := κ) C1).toFinset := (Set.Finite.mem_toFinset _).mpr hV
  rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
  refine Matrix.posSemidef_sum _ (fun V' hV' => term_psd U C2 L V' ?_)
  have := Finset.mem_of_mem_erase hV'
  rw [Set.Finite.mem_toFinset] at this
  exact this.1

lemma hc_mul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g * hS.cfc h = hS.cfc (fun x => g x * h x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2
  calc (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
        ((hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ))
      = (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        (star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ)) *
        diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        simp

lemma hc_congr {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ)
    (hgh : ∀ i, g (hS.eigenvalues i) = h (hS.eigenvalues i)) : hS.cfc g = hS.cfc h := by
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [hgh i]

lemma hc_id {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun x => x) = S := by
  rw [← hS.cfc_eq]
  exact cfc_id' ℝ S hS

lemma hc_one {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 1) = 1 := by
  rw [← hS.cfc_eq]
  exact cfc_const_one ℝ S hS

lemma hc_zero {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 0) = 0 := by
  rw [← hS.cfc_eq]
  exact cfc_const_zero ℝ S

lemma hc_herm {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ) : (hS.cfc g)ᴴ = hS.cfc g := by
  rw [← hS.cfc_eq]
  exact (cfc_predicate g S).star_eq

lemma hc_psd {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g (hS.eigenvalues i)) : (hS.cfc g).PosSemidef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hD : (diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    show (0 : ℂ) ≤ ((g (hS.eigenvalues i) : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (hg i)
  have := hD.mul_mul_conjTranspose_same (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this


lemma hc_sub {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g - hS.cfc h = hS.cfc (fun x => g x - h x) := by
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_sub, diagonal_sub]
  congr 2
  funext i
  simp

lemma hc_smul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (c : ℝ) (g : ℝ → ℝ) :
    (c : ℂ) • hS.cfc g = hS.cfc (fun x => c * g x) := by
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_smul, ← diagonal_smul]
  congr 2
  funext i
  simp

lemma eig_ge_one (F : Matrix ι ι ℂ) (hF : F.PosSemidef) (hY : (1 + F).IsHermitian) (i : ι) :
    1 ≤ hY.eigenvalues i := by
  rw [hY.eigenvalues_eq i, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, map_add]
  have h1 : RCLike.re (star ⇑(hY.eigenvectorBasis i) ⬝ᵥ ⇑(hY.eigenvectorBasis i)) = 1 := by
    have hn : ‖hY.eigenvectorBasis i‖ = 1 := hY.eigenvectorBasis.orthonormal.1 i
    have h2 := EuclideanSpace.inner_eq_star_dotProduct (hY.eigenvectorBasis i) (hY.eigenvectorBasis i)
    rw [dotProduct_comm] at h2
    rw [← h2, inner_self_eq_norm_sq_to_K, hn]
    simp
  have h3 := hF.re_dotProduct_nonneg (hY.eigenvectorBasis i)
  linarith

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma norm_le_one_of {Z : Matrix ι ι ℂ} (h : (1 - Zᴴ * Z).PosSemidef) : ‖Z‖ ≤ 1 := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ star Z * Z := by
    rw [Matrix.star_eq_conjTranspose]; exact (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg
  have h1 : star Z * Z ≤ 1 := by rw [Matrix.le_iff, Matrix.star_eq_conjTranspose]; exact h
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr h1
  rw [CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg Z]

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma key_bound (U : κ → Matrix ι ι ℂ) (C1 C2 γ : ℝ) (hC2 : 0 < C2) (hγ : 0 < γ) (L : ℕ)
    (hL : 1 ≤ L) (hk : 0 < Fintype.card κ) (V : Matrix κ κ ℂ) (hV : V ∈ Wset κ C1) :
    SuperaddPerm.opNorm (Hop γ (Fop U C1 C2 L) * opA U V * Hop γ (Fop U C1 C2 L)) ≤
      γ * (C2 * Fintype.card κ) := by
  set F := Fop U C1 C2 L with hFdef
  have hF : F.PosSemidef := Fop_psd U C1 C2 L
  set Y := 1 + F with hYdef
  have hYpsd : Y.PosSemidef := Matrix.PosSemidef.one.add hF
  have hYH : Y.IsHermitian := hYpsd.1
  have hev : ∀ i, 1 ≤ hYH.eigenvalues i := eig_ge_one F hF hYH
  set c : ℝ := C2 * Fintype.card κ with hc
  have hc0 : 0 < c := by rw [hc]; have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hk
                         positivity
  set X := (((C2 * (Fintype.card κ : ℝ)) : ℝ) : ℂ)⁻¹ • opA U V with hX
  have hXH : Xᴴ = X := by
    rw [hX, Matrix.conjTranspose_smul, opA_herm U V hV.1, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
  have hH : Hop γ F = hYH.cfc (fun x => Real.sqrt γ * (Real.sqrt x)⁻¹) := by
    unfold Hop SuperaddPerm.hermFun
    rw [dif_pos hYH]
  set R := hYH.cfc (fun x => (Real.sqrt x)⁻¹) with hR
  have hHR : Hop γ F = ((Real.sqrt γ : ℝ) : ℂ) • R := by rw [hH, hR, hc_smul]
  have hRH : Rᴴ = R := hc_herm _ _
  have hRYR : R * Y * R = 1 := by
    conv_lhs => rw [← hc_id hYH]
    rw [hR, hc_mul, hc_mul, ← hc_one hYH]
    apply hc_congr
    intro i
    have h1 := hev i
    have hpos : 0 < Real.sqrt (hYH.eigenvalues i) := Real.sqrt_pos.mpr (by linarith)
    have hsq := Real.mul_self_sqrt (show 0 ≤ hYH.eigenvalues i by linarith)
    field_simp
    linarith
  have hRpsd : R.PosSemidef := by
    apply hc_psd
    intro i
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h1R : (1 - R).PosSemidef := by
    rw [← hc_one hYH, hR, hc_sub]
    apply hc_psd
    intro i
    have h1 := hev i
    have : 1 ≤ Real.sqrt (hYH.eigenvalues i) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
    have : (Real.sqrt (hYH.eigenvalues i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  have hXY : (Y - X ^ (2 * L)).PosSemidef := by
    have h := Fop_ge U C1 C2 L V hV
    have e : Y - X ^ (2 * L) = 1 + (F - term U C2 L V) := by
      rw [hYdef, term, ← hX]; abel
    rw [e]; exact Matrix.PosSemidef.one.add h
  have hXX : (Y - X * X).PosSemidef := by
    have ha : (0 : Matrix ι ι ℂ) ≤ X * X := by
      rw [Matrix.nonneg_iff_posSemidef]
      have := Matrix.posSemidef_conjTranspose_mul_self X
      rwa [hXH] at this
    have hle1 : (X * X) ^ L ≤ Y := by
      rw [Matrix.le_iff, ← sq, ← pow_mul]; exact hXY
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hLH := CFC.rpow_le_rpow (p := (L : ℝ)⁻¹)
      ⟨inv_nonneg.mpr hLpos.le, inv_le_one_of_one_le₀ (by exact_mod_cast hL)⟩ hle1
    rw [← CFC.rpow_natCast (X * X) L ha,
      CFC.rpow_rpow_of_exponent_nonneg (X * X) _ _ hLpos.le (inv_nonneg.mpr hLpos.le) ha,
      mul_inv_cancel₀ hLpos.ne', CFC.rpow_one (X * X) ha] at hLH
    have hY0 : (0 : Matrix ι ι ℂ) ≤ Y := hYpsd.nonneg
    have hYle : Y ^ ((L : ℝ)⁻¹) ≤ Y := by
      rw [CFC.rpow_eq_cfc_real hY0, hYH.cfc_eq, Matrix.le_iff]
      rw [show Y - hYH.cfc (fun x => x ^ (L : ℝ)⁻¹) =
          hYH.cfc (fun x => x) - hYH.cfc (fun x => x ^ (L : ℝ)⁻¹) by rw [hc_id hYH]]
      rw [hc_sub]
      apply hc_psd
      intro i
      have h1 := hev i
      have := Real.rpow_le_rpow_of_exponent_le h1 (inv_le_one_of_one_le₀ (by exact_mod_cast hL) :
        (L : ℝ)⁻¹ ≤ 1)
      rw [Real.rpow_one] at this
      linarith
    exact Matrix.le_iff.mp (le_trans hLH hYle)
  have hZ : (1 - (X * R)ᴴ * (X * R)).PosSemidef := by
    have e : 1 - (X * R)ᴴ * (X * R) = R * (Y - X * X) * Rᴴ := by
      rw [Matrix.conjTranspose_mul, hRH, hXH, Matrix.mul_sub, Matrix.sub_mul, hRYR]
      simp only [Matrix.mul_assoc]
    rw [e]; exact hXX.mul_mul_conjTranspose_same R
  have hZn : ‖X * R‖ ≤ 1 := norm_le_one_of hZ
  have hRn : ‖R‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg R hRpsd.nonneg).mpr (Matrix.le_iff.mpr h1R)
  have hsγ : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = ((γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ.le]
  have e : Hop γ F * opA U V * Hop γ F = ((γ * c : ℝ) : ℂ) • (R * X * R) := by
    rw [hHR, hX]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [hsγ, hc]
    have hc0' : (((C2 * (Fintype.card κ : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hc0.ne'
    push_cast
    push_cast at hc0'
    field_simp
  show ‖Hop γ F * opA U V * Hop γ F‖ ≤ γ * c
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hRXR : ‖R * X * R‖ ≤ 1 := by
    calc ‖R * X * R‖ = ‖R * (X * R)‖ := by rw [Matrix.mul_assoc]
      _ ≤ ‖R‖ * ‖X * R‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
  calc γ * c * ‖R * X * R‖ ≤ γ * c * 1 := by gcongr
    _ = γ * c := mul_one _

lemma hs_eq (X : Matrix κ κ ℂ) :
    hsNorm X = ‖(WithLp.toLp 2 (fun p : κ × κ => X p.1 p.2) : EuclideanSpace ℂ (κ × κ))‖ := by
  rw [EuclideanSpace.norm_eq, hsNorm, Fintype.sum_prod_type]

lemma hs_add (A B : Matrix κ κ ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  rw [hs_eq, hs_eq, hs_eq]
  have : (WithLp.toLp 2 (fun p : κ × κ => (A + B) p.1 p.2) : EuclideanSpace ℂ (κ × κ)) =
      WithLp.toLp 2 (fun p : κ × κ => A p.1 p.2) + WithLp.toLp 2 (fun p : κ × κ => B p.1 p.2) := by
    ext p; simp
  rw [this]
  exact norm_add_le _ _

lemma hs_smul (c : ℝ) (A : Matrix κ κ ℂ) : hsNorm ((c : ℂ) • A) = |c| * hsNorm A := by
  rw [hs_eq, hs_eq]
  have : (WithLp.toLp 2 (fun p : κ × κ => ((c : ℂ) • A) p.1 p.2) : EuclideanSpace ℂ (κ × κ)) =
      (c : ℂ) • WithLp.toLp 2 (fun p : κ × κ => A p.1 p.2) := by
    ext p; simp
  rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma hs_nonneg (A : Matrix κ κ ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

lemma hs_sq' (A : Matrix κ κ ℂ) : hsNorm A ^ 2 = ∑ I, ∑ J, ‖A I J‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg (fun I _ => Finset.sum_nonneg (fun J _ => by positivity)))]

lemma entry_le_hs (A : Matrix κ κ ℂ) (I J : κ) : ‖A I J‖ ≤ hsNorm A := by
  have h1 : ‖A I J‖ ^ 2 ≤ hsNorm A ^ 2 := by
    rw [hs_sq']
    calc ‖A I J‖ ^ 2 ≤ ∑ J', ‖A I J'‖ ^ 2 :=
          Finset.single_le_sum (f := fun J' => ‖A I J'‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ J)
      _ ≤ ∑ I', ∑ J', ‖A I' J'‖ ^ 2 :=
          Finset.single_le_sum (f := fun I' => ∑ J', ‖A I' J'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ I)
  by_contra hc
  push_neg at hc
  nlinarith [norm_nonneg (A I J), hs_nonneg A]

lemma hs_zero_iff (A : Matrix κ κ ℂ) : hsNorm A = 0 ↔ A = 0 := by
  rw [hs_eq, norm_eq_zero]
  constructor
  · intro h
    ext I J
    have := congrArg (fun x : EuclideanSpace ℂ (κ × κ) => x (I, J)) h
    simpa using this
  · intro h; subst h; ext p; simp

lemma opA_add (U : κ → Matrix ι ι ℂ) (A B : Matrix κ κ ℂ) :
    opA U (A + B) = opA U A + opA U B := by
  unfold opA
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  split_ifs <;> simp [add_smul]

lemma opA_smul (U : κ → Matrix ι ι ℂ) (c : ℂ) (A : Matrix κ κ ℂ) :
    opA U (c • A) = c • opA U A := by
  unfold opA
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  split_ifs <;> simp [smul_smul]

lemma opNorm_add (A B : Matrix ι ι ℂ) :
    SuperaddPerm.opNorm (A + B) ≤ SuperaddPerm.opNorm A + SuperaddPerm.opNorm B := by
  unfold SuperaddPerm.opNorm
  rw [map_add]
  exact norm_add_le _ _

lemma opNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    SuperaddPerm.opNorm (c • A) = ‖c‖ * SuperaddPerm.opNorm A := by
  unfold SuperaddPerm.opNorm
  rw [map_smul, norm_smul]

lemma opNorm_sum {α : Type} (t : Finset α) (A : α → Matrix ι ι ℂ) :
    SuperaddPerm.opNorm (∑ a ∈ t, A a) ≤ ∑ a ∈ t, SuperaddPerm.opNorm (A a) := by
  unfold SuperaddPerm.opNorm
  rw [map_sum]
  exact norm_sum_le _ _

lemma opNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ SuperaddPerm.opNorm A := norm_nonneg _

/-- symmetric rounding -/
noncomputable def sround (x : ℝ) : ℤ := if 0 ≤ x then round x else -round (-x)

lemma sround_err (x : ℝ) : |x - (sround x : ℝ)| ≤ 1 / 2 := by
  unfold sround
  split_ifs with h
  · exact abs_sub_round x
  · have := abs_sub_round (-x)
    rw [show x - ((-round (-x) : ℤ) : ℝ) = -((-x) - (round (-x) : ℝ)) by push_cast; ring, abs_neg]
    exact this

lemma sround_neg (x : ℝ) : sround (-x) = -sround x := by
  unfold sround
  rcases lt_trichotomy x 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]; ring
  · subst h; simp
  · rw [if_neg (by linarith), if_pos (by linarith), neg_neg]

noncomputable def rC (z : ℂ) : ℂ := (sround z.re : ℂ) + (sround z.im : ℂ) * Complex.I

lemma rC_star (z : ℂ) : rC (star z) = star (rC z) := by
  unfold rC
  rw [Complex.star_def, Complex.conj_re, Complex.conj_im, sround_neg]
  apply Complex.ext <;> simp

lemma rC_zero : rC 0 = 0 := by
  unfold rC sround
  simp

lemma rC_err (z : ℂ) : ‖z - rC z‖ ^ 2 ≤ 1 / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 := sround_err z.re
  have h2 := sround_err z.im
  have hre : (z - rC z).re = z.re - (sround z.re : ℝ) := by simp [rC]
  have him : (z - rC z).im = z.im - (sround z.im : ℝ) := by simp [rC]
  rw [hre, him]
  have a1 : (z.re - (sround z.re : ℝ)) * (z.re - (sround z.re : ℝ)) ≤ 1 / 4 := by
    have := abs_le.mp h1; nlinarith
  have a2 : (z.im - (sround z.im : ℝ)) * (z.im - (sround z.im : ℝ)) ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  linarith

noncomputable def Vround (W : Matrix κ κ ℂ) : Matrix κ κ ℂ := Matrix.of fun I J => rC (W I J)

lemma Vround_props (W : Matrix κ κ ℂ) (hW : IsZeroDiagHerm W) :
    (Vround W).IsHermitian ∧ (∀ I, Vround W I I = 0) ∧
    (∀ I J, ∃ a b : ℤ, Vround W I J = (a : ℂ) + (b : ℂ) * Complex.I) ∧
    IsZeroDiagHerm (W - Vround W) ∧
    hsNorm (W - Vround W) ^ 2 ≤ (Fintype.card κ : ℝ) ^ 2 / 2 := by
  have hs : ∀ I J, star (W J I) = W I J := by
    intro I J
    have h := congrFun (congrFun hW.1.eq I) J
    rw [Matrix.conjTranspose_apply] at h
    exact h
  have hVH : (Vround W).IsHermitian := by
    ext I J
    simp only [Matrix.conjTranspose_apply, Vround, Matrix.of_apply]
    rw [← rC_star, hs]
  have hVd : ∀ I, Vround W I I = 0 := by
    intro I; simp only [Vround, Matrix.of_apply, hW.2 I, rC_zero]
  refine ⟨hVH, hVd, fun I J => ⟨sround (W I J).re, sround (W I J).im, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hW.1.sub hVH
  · intro I; rw [Matrix.sub_apply, hW.2 I, hVd I, sub_zero]
  · rw [hs_sq']
    calc ∑ I, ∑ J, ‖(W - Vround W) I J‖ ^ 2 ≤ ∑ I : κ, ∑ J : κ, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun J _ => ?_))
          rw [Matrix.sub_apply]
          exact rC_err (W I J)
      _ = (Fintype.card κ : ℝ) ^ 2 / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end P2

open P2 in
theorem solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hn : 2 ≤ Fintype.card ι) (hk : 2 ≤ Fintype.card κ)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (C1 C2 γ : ℝ) (hC1 : 2 < C1) (hC2 : 0 < C2) (hγ : 0 < γ) (L : ℕ) (hL : 1 ≤ L)
    (W : Matrix κ κ ℂ) (hW : IsZeroDiagHerm W) :
    SuperaddPerm.opNorm (Hop γ (Fop U C1 C2 L) * opA U W * Hop γ (Fop U C1 C2 L)) ≤
      C2 * γ / (Real.sqrt C1 - Real.sqrt 2) * hsNorm W := by
  set H := Hop γ (Fop U C1 C2 L) with hHdef
  set f : Matrix κ κ ℂ → ℝ := fun A => SuperaddPerm.opNorm (H * opA U A * H) with hfdef
  have hf_add : ∀ A B, f (A + B) ≤ f A + f B := by
    intro A B
    simp only [hfdef]
    rw [opA_add, Matrix.mul_add, Matrix.add_mul]
    exact opNorm_add _ _
  have hf_smul : ∀ (c : ℝ) A, f ((c : ℂ) • A) = |c| * f A := by
    intro c A
    simp only [hfdef]
    rw [opA_smul, Matrix.mul_smul, Matrix.smul_mul, opNorm_smul, Complex.norm_real,
      Real.norm_eq_abs]
  have hf0 : f 0 = 0 := by
    have := hf_smul 0 0
    simpa using this
  have hf_nonneg : ∀ A, 0 ≤ f A := fun A => opNorm_nonneg _
  set M0 : ℝ := ∑ I, ∑ J, SuperaddPerm.opNorm (H * ((U I)ᴴ * U J) * H) with hM0
  have hcrude : ∀ A, f A ≤ M0 * hsNorm A := by
    intro A
    simp only [hfdef]
    have e : H * opA U A * H = ∑ I, ∑ J, (if I = J then (0 : ℂ) else A I J) •
        (H * ((U I)ᴴ * U J) * H) := by
      unfold opA
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    refine (opNorm_sum _ _).trans ?_
    rw [hM0, Finset.sum_mul]
    refine Finset.sum_le_sum (fun I _ => ?_)
    refine (opNorm_sum _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun J _ => ?_)
    rw [opNorm_smul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (opNorm_nonneg _)
    split_ifs
    · simp [hs_nonneg]
    · exact entry_le_hs A I J
  set Sset : Set ℝ := {r : ℝ | ∃ A : Matrix κ κ ℂ, IsZeroDiagHerm A ∧ A ≠ 0 ∧ r = f A / hsNorm A}
    with hSset
  have hbdd : BddAbove Sset := by
    refine ⟨M0, ?_⟩
    rintro r ⟨A, _, hA0, rfl⟩
    have hpos : 0 < hsNorm A := lt_of_le_of_ne (hs_nonneg A) (fun h => hA0 ((hs_zero_iff A).mp h.symm))
    rw [div_le_iff₀ hpos]
    exact hcrude A
  by_cases hW0 : W = 0
  · subst hW0
    have : f 0 = 0 := hf0
    simp only [hfdef] at this
    rw [this, (hs_zero_iff (0 : Matrix κ κ ℂ)).mpr rfl, mul_zero]
  have hne : Sset.Nonempty := ⟨_, W, hW, hW0, rfl⟩
  set s := sSup Sset with hsdef
  have hs0 : 0 ≤ s := by
    obtain ⟨r, hr⟩ := hne
    have := le_csSup hbdd hr
    obtain ⟨A, _, _, rfl⟩ := hr
    exact le_trans (div_nonneg (hf_nonneg A) (hs_nonneg A)) this
  have hfs : ∀ A, IsZeroDiagHerm A → f A ≤ s * hsNorm A := by
    intro A hA
    by_cases hA0 : A = 0
    · subst hA0; rw [hf0, (hs_zero_iff (0 : Matrix κ κ ℂ)).mpr rfl, mul_zero]
    have hpos : 0 < hsNorm A := lt_of_le_of_ne (hs_nonneg A) (fun h => hA0 ((hs_zero_iff A).mp h.symm))
    have := le_csSup hbdd ⟨A, hA, hA0, rfl⟩
    rw [div_le_iff₀ hpos] at this
    exact this
  have hkR : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (show 0 < Fintype.card κ by omega)
  have hs2 : Real.sqrt 2 < Real.sqrt C1 := Real.sqrt_lt_sqrt (by norm_num) hC1
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2pos : 0 < Real.sqrt 2 := by positivity
  set a : ℝ := Real.sqrt C1 - 1 / Real.sqrt 2 with ha
  have hinv2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp
    linarith [hsq2]
  have ha0 : 0 < a := by
    rw [ha, hinv2]; linarith
  have hstep : ∀ A, IsZeroDiagHerm A → A ≠ 0 →
      f A / hsNorm A ≤ (γ * C2 + s / Real.sqrt 2) / a := by
    intro A hA hA0
    have hApos : 0 < hsNorm A :=
      lt_of_le_of_ne (hs_nonneg A) (fun h => hA0 ((hs_zero_iff A).mp h.symm))
    set k : ℝ := (Fintype.card κ : ℝ) with hk'
    set lam : ℝ := a * k / hsNorm A with hlam
    have hlam0 : 0 < lam := by positivity
    set B := (lam : ℂ) • A with hB
    have hBz : IsZeroDiagHerm B := by
      refine ⟨?_, ?_⟩
      · rw [hB]
        have : ((lam : ℂ) • A)ᴴ = (lam : ℂ) • A := by
          rw [Matrix.conjTranspose_smul, hA.1.eq, Complex.star_def, Complex.conj_ofReal]
        exact this
      · intro I; rw [hB, Matrix.smul_apply, hA.2 I, smul_zero]
    have hBn : hsNorm B = a * k := by
      rw [hB, hs_smul, abs_of_pos hlam0, hlam]
      field_simp
    obtain ⟨hVH, hVd, hVint, hδz, hδn⟩ := Vround_props B hBz
    set V := Vround B with hV
    set δ := B - V with hδ
    have hδn' : hsNorm δ ≤ k / Real.sqrt 2 := by
      have h1 : hsNorm δ ^ 2 ≤ (k / Real.sqrt 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; exact hδn
      have h2 : 0 ≤ k / Real.sqrt 2 := by positivity
      by_contra hc
      push_neg at hc
      nlinarith [hs_nonneg δ]
    have hVeq : V = B + ((-1 : ℝ) : ℂ) • δ := by
      rw [hδ]; push_cast; simp
    have hVup : hsNorm V ≤ a * k + k / Real.sqrt 2 := by
      have h1 := hs_add B (((-1 : ℝ) : ℂ) • δ)
      rw [← hVeq, hs_smul (-1) δ, abs_neg, abs_one, one_mul, hBn] at h1
      linarith
    have hVlow : a * k - k / Real.sqrt 2 ≤ hsNorm V := by
      have : B = V + δ := by rw [hδ]; abel
      have h := hs_add V δ
      rw [← this, hBn] at h
      linarith
    have hVtr : (V * V).trace.re = hsNorm V ^ 2 := by
      rw [trace_sq_herm V hVH, hs_sq']
    have hC1k : a * k + k / Real.sqrt 2 = Real.sqrt C1 * k := by
      rw [ha]; field_simp; ring
    have hVmem : V ∈ Wset κ C1 := by
      refine ⟨hVH, hVd, hVint, ?_, ?_⟩
      · rw [hVtr]
        have : 0 < a * k - k / Real.sqrt 2 := by
          rw [ha, hinv2]
          have : Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 := by ring
          nlinarith
        nlinarith [hs_nonneg V]
      · rw [hVtr]
        have h1 : hsNorm V ≤ Real.sqrt C1 * k := by rw [← hC1k]; exact hVup
        have h2 : (Real.sqrt C1 * k) ^ 2 = C1 * k ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
        rw [← h2]
        exact pow_le_pow_left₀ (hs_nonneg V) h1 2
    have hfV : f V ≤ γ * (C2 * k) := by
      simp only [hfdef]
      exact key_bound U C1 C2 γ hC2 hγ L hL (by omega) V hVmem
    have hfδ : f δ ≤ s * (k / Real.sqrt 2) :=
      (hfs δ hδz).trans (mul_le_mul_of_nonneg_left hδn' hs0)
    have hfB : f B ≤ γ * (C2 * k) + s * (k / Real.sqrt 2) := by
      have : B = V + δ := by rw [hδ]; abel
      rw [this]
      exact (hf_add V δ).trans (add_le_add hfV hfδ)
    have hfB' : f B = lam * f A := by rw [hB, hf_smul, abs_of_pos hlam0]
    rw [hfB'] at hfB
    rw [div_le_div_iff₀ hApos ha0]
    have hlamA : lam * hsNorm A = a * k := by rw [hlam]; field_simp
    have key : f A * a * k ≤ (γ * C2 + s / Real.sqrt 2) * hsNorm A * k := by
      have e1 : f A * a * k = (lam * f A) * hsNorm A := by
        rw [mul_assoc, ← hlamA]; ring
      rw [e1]
      calc lam * f A * hsNorm A ≤ (γ * (C2 * k) + s * (k / Real.sqrt 2)) * hsNorm A :=
            mul_le_mul_of_nonneg_right hfB (hs_nonneg A)
        _ = (γ * C2 + s / Real.sqrt 2) * hsNorm A * k := by ring
    nlinarith
  have hs_le : s ≤ (γ * C2 + s / Real.sqrt 2) / a := by
    apply csSup_le hne
    rintro r ⟨A, hA, hA0, rfl⟩
    exact hstep A hA hA0
  have hden : 0 < Real.sqrt C1 - Real.sqrt 2 := by linarith
  have hs_final : s ≤ C2 * γ / (Real.sqrt C1 - Real.sqrt 2) := by
    rw [le_div_iff₀ ha0] at hs_le
    rw [le_div_iff₀ hden]
    have e : a = Real.sqrt C1 - Real.sqrt 2 + 1 / Real.sqrt 2 := by
      rw [ha, hinv2]; ring
    rw [e] at hs_le
    have e2 : s / Real.sqrt 2 = s * (1 / Real.sqrt 2) := by ring
    rw [e2] at hs_le
    nlinarith
  calc f W ≤ s * hsNorm W := hfs W hW
    _ ≤ C2 * γ / (Real.sqrt C1 - Real.sqrt 2) * hsNorm W :=
        mul_le_mul_of_nonneg_right hs_final (hs_nonneg W)
