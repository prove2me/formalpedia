-- Prove2me | solution 1 for ExplicitSuperadd.explicit_family_estimates
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:21:04.215918+00:00
-- url     : https://prove2.me/submissions/8af60073-faa1-4c7b-a68c-931b9dd0da00

import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
import Definitions.hex_7d.hex_51.Def_ExplicitSuperadd_FinalParams
import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Theorems.hex_79.hex_cc.Thm_ExplicitSuperadd_lemma_3
import Theorems.hex_2e.hex_3f.Thm_ExplicitSuperadd_proposition_2
import Theorems.hex_ec.hex_f7.Thm_ExplicitSuperadd_proposition_3
import Theorems.hex_6f.hex_5b.Thm_ExplicitSuperadd_corollary_1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open ExplicitSuperadd
open Matrix
open scoped ComplexOrder

namespace NA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cjS (n : Type) [Fintype n] [DecidableEq n] : Matrix n n ℂ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { (Complex.conjAe.toAlgHom).mapMatrix with
    map_star' := by
      intro A
      ext i j
      simp [Matrix.star_apply, Complex.conjAe] }

lemma cjS_apply (A : Matrix ι ι ℂ) : cjS ι A = A.map (starRingEnd ℂ) := by
  ext i j
  simp [cjS, Complex.conjAe]

lemma cjS_cont : Continuous (cjS ι) := by
  have : (cjS ι : Matrix ι ι ℂ → Matrix ι ι ℂ) = fun A => A.map (starRingEnd ℂ) := by
    funext A; exact cjS_apply A
  rw [this]
  exact Continuous.matrix_map continuous_id Complex.continuous_conj

lemma cfc_real (Y : Matrix ι ι ℂ) (hY : Y.IsHermitian) (hYr : Y.map (starRingEnd ℂ) = Y)
    (f : ℝ → ℝ) : (hY.cfc f).map (starRingEnd ℂ) = hY.cfc f := by
  rw [← hY.cfc_eq f, ← cjS_apply]
  have hsa : IsSelfAdjoint Y := hY
  have hsa' : IsSelfAdjoint (cjS ι Y) := by rw [cjS_apply, hYr]; exact hsa
  rw [StarAlgHomClass.map_cfc (cjS ι) f Y ((Matrix.finite_real_spectrum).continuousOn f)
    cjS_cont hsa hsa', cjS_apply, hYr]

lemma map_mul_c {m : Type} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) :=
  Matrix.map_mul

lemma map_ct_c {m : Type} (A : Matrix m m ℂ) :
    (Aᴴ).map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

lemma map_map_c {m : Type} (A : Matrix m m ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
  ext i j; simp

lemma trace_map_c {m : Type} [Fintype m] (A : Matrix m m ℂ) :
    (A.map (starRingEnd ℂ)).trace = starRingEnd ℂ A.trace := by
  simp [Matrix.trace, map_sum]

lemma map_one_c {m : Type} [DecidableEq m] : (1 : Matrix m m ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; simp [Matrix.one_apply]

lemma map_sub_c {m : Type} (A B : Matrix m m ℂ) :
    (A - B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) := by
  ext i j; simp

lemma chanConj_eq {κ : Type} [Fintype κ] [DecidableEq κ] (U : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I) (hHr : H.map (starRingEnd ℂ) = H) :
    chanConj (chanPhi U H) = chanPhi U H := by
  funext X
  ext I J
  simp only [chanConj, chanPhi, Matrix.map_apply]
  have e1 : starRingEnd ℂ (U I * H * X.map (starRingEnd ℂ) * H * (U J)ᴴ).trace =
      (U I * H * X * H * (U J)ᴴ).trace := by
    rw [← trace_map_c]
    simp only [map_mul_c, map_ct_c, hUr, hHr, map_map_c]
  have e2 : starRingEnd ℂ ((1 - H * H) * X.map (starRingEnd ℂ)).trace = ((1 - H * H) * X).trace := by
    rw [← trace_map_c]
    simp only [map_mul_c, map_sub_c, map_one_c, hHr, map_map_c]
  rw [map_mul, map_add, e1]
  split_ifs
  · rw [e2]; simp
  · simp

section TaddSec
variable {Q : ℕ} [NeZero Q]

def permM (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = g y then 1 else 0

lemma permM_conj (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) (A : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ)
    (x y : ZMod Q × ZMod Q) : (permM g * A * (permM g)ᴴ) x y = A (g.symm x) (g.symm y) := by
  have hiff : ∀ x z : ZMod Q × ZMod Q, (x = g z) ↔ (z = g.symm x) := by
    intro x z; constructor <;> intro h <;> subst h <;> simp
  have hs : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
    intro c _; split_ifs <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permM, hiff]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hs,
    mul_ite, mul_one, mul_zero]

lemma permM_unitary (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) :
    permM g ∈ Matrix.unitaryGroup (ZMod Q × ZMod Q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h := permM_conj g 1
  rw [Matrix.mul_one] at h
  ext x y
  rw [h, Matrix.one_apply, Matrix.one_apply]
  simp

lemma permM_real (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) :
    (permM g).map (starRingEnd ℂ) = permM g := by
  ext x y; simp only [Matrix.map_apply, permM]; split_ifs <;> simp

def gBA : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1 + 2 * y.2, y.2)
  invFun x := (x.1 - 2 * x.2, x.2)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

def gAB : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1, y.2 + 2 * y.1)
  invFun x := (x.1, x.2 - 2 * x.1)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

def gBAi : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1 - 2 * y.2, y.2)
  invFun x := (x.1 + 2 * x.2, x.2)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

lemma Tadd_eq (M : ℕ) (i : Fin M) :
    Tadd Q M i = permM gBA ^ (i : ℕ) * permM gAB * permM gBAi ^ (i : ℕ) := rfl

lemma Tadd_unitary (M : ℕ) (i : Fin M) : Tadd Q M i ∈ Matrix.unitaryGroup (ZMod Q × ZMod Q) ℂ := by
  rw [Tadd_eq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.pow_mem _ (permM_unitary _) _)
    (permM_unitary _)) (Submonoid.pow_mem _ (permM_unitary _) _)

lemma Tadd_real (M : ℕ) (i : Fin M) : (Tadd Q M i).map (starRingEnd ℂ) = Tadd Q M i := by
  have h : ∀ A : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ,
      A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A := fun A => rfl
  rw [h, Tadd_eq, map_mul, map_mul, map_pow, map_pow, ← h, ← h, ← h, permM_real, permM_real,
    permM_real]

end TaddSec

section FSec
variable {κ : Type} [Fintype κ] [DecidableEq κ]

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

lemma opA_conj (U : κ → Matrix ι ι ℂ) (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I)
    (V : Matrix κ κ ℂ) : (opA U V).map (starRingEnd ℂ) = opA U (V.map (starRingEnd ℂ)) := by
  have hUe : ∀ I a b, starRingEnd ℂ (U I a b) = U I a b := by
    intro I a b
    have h := congrFun (congrFun (hUr I) a) b
    simpa [Matrix.map_apply] using h
  ext a b
  simp only [opA, Matrix.map_apply, Matrix.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  split_ifs with h
  · simp
  · simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      map_mul, map_sum, Complex.star_def, Complex.conj_conj, hUe]

lemma term_conj (U : κ → Matrix ι ι ℂ) (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I) (C2 : ℝ)
    (L : ℕ) (V : Matrix κ κ ℂ) :
    (term U C2 L V).map (starRingEnd ℂ) = term U C2 L (V.map (starRingEnd ℂ)) := by
  have h : ∀ A : Matrix ι ι ℂ, A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A := fun A => rfl
  unfold term
  rw [h, map_pow, ← h]
  congr 1
  rw [← opA_conj U hUr V]
  ext a b
  simp [Matrix.map_apply, Matrix.smul_apply]

lemma Wset_conj (C1 : ℝ) (V : Matrix κ κ ℂ) (hV : V ∈ Wset κ C1) :
    V.map (starRingEnd ℂ) ∈ Wset κ C1 := by
  obtain ⟨hH, hd, hint, hpos, hle⟩ := hV
  have htr : ((V.map (starRingEnd ℂ)) * (V.map (starRingEnd ℂ))).trace.re = (V * V).trace.re := by
    rw [← map_mul_c, trace_map_c]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, ← map_ct_c, hH.eq]
  · intro I; simp [hd I]
  · intro I J
    obtain ⟨a, b, hab⟩ := hint I J
    refine ⟨a, -b, ?_⟩
    simp only [Matrix.map_apply, hab, map_add, map_mul, map_intCast, Complex.conj_I]
    push_cast; ring
  · rw [htr]; exact hpos
  · rw [htr]; exact hle

lemma Fop_real (U : κ → Matrix ι ι ℂ) (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I)
    (C1 C2 : ℝ) (L : ℕ) : (Fop U C1 C2 L).map (starRingEnd ℂ) = Fop U C1 C2 L := by
  have h : ∀ A : Matrix ι ι ℂ, A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A := fun A => rfl
  rw [Fop_eq, h, map_sum]
  simp only [← h, term_conj U hUr]
  refine Finset.sum_nbij' (fun V => V.map (starRingEnd ℂ)) (fun V => V.map (starRingEnd ℂ))
    ?_ ?_ ?_ ?_ ?_
  · intro V hV
    rw [Set.Finite.mem_toFinset] at hV ⊢
    exact Wset_conj C1 V hV
  · intro V hV
    rw [Set.Finite.mem_toFinset] at hV ⊢
    exact Wset_conj C1 V hV
  · intro V _; exact map_map_c V
  · intro V _; exact map_map_c V
  · intro V _; rfl

lemma hop_facts (F : Matrix ι ι ℂ) (hF : F.PosSemidef) (hFr : F.map (starRingEnd ℂ) = F)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (Hop γ F).PosSemidef ∧ (1 - Hop γ F).PosSemidef ∧
      Hop γ F * Hop γ F = (γ : ℂ) • (1 + F)⁻¹ ∧ (Hop γ F).map (starRingEnd ℂ) = Hop γ F := by
  have hY : (1 + F).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hF.1.eq]
  set f : ℝ → ℝ := fun x => Real.sqrt γ * (Real.sqrt x)⁻¹ with hf
  have hHeq : Hop γ F = hY.cfc f := by
    unfold Hop SuperaddPerm.hermFun
    rw [dif_pos hY]
  have hev := eig_ge_one F hF hY
  have hsg : Real.sqrt γ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hγ0.le hγ1
  have hfpos : ∀ i, 0 ≤ f (hY.eigenvalues i) := by
    intro i; simp only [hf]; positivity
  have hfle : ∀ i, f (hY.eigenvalues i) ≤ 1 := by
    intro i
    simp only [hf]
    have h1 : 1 ≤ Real.sqrt (hY.eigenvalues i) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (hev i)
    have h2 : (Real.sqrt (hY.eigenvalues i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : 0 ≤ (Real.sqrt (hY.eigenvalues i))⁻¹ := by positivity
    nlinarith [Real.sqrt_nonneg γ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hHeq]; exact hc_psd hY f hfpos
  · have h1 : (1 : Matrix ι ι ℂ) - hY.cfc f = hY.cfc (fun x => 1 - f x) := by
      have := hc_sub hY (fun _ => 1) f
      rw [hc_one] at this
      exact this
    rw [hHeq, h1]
    exact hc_psd hY _ (fun i => by linarith [hfle i])
  · have hinv : (1 + F)⁻¹ = hY.cfc (fun x => x⁻¹) := by
      apply Matrix.inv_eq_left_inv
      have hid : hY.cfc (fun x => x) = 1 + F := hc_id hY
      calc hY.cfc (fun x => x⁻¹) * (1 + F) = hY.cfc (fun x => x⁻¹) * hY.cfc (fun x => x) := by
            rw [hid]
        _ = hY.cfc (fun _ => 1) := by
            rw [hc_mul]
            apply hc_congr
            intro i
            have := hev i
            field_simp
        _ = 1 := hc_one hY
    rw [hinv, hc_smul, hHeq, hc_mul]
    apply hc_congr
    intro i
    have h0 : 0 < hY.eigenvalues i := by linarith [hev i]
    simp only [hf]
    have e1 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ0.le
    have e2 : (Real.sqrt (hY.eigenvalues i))⁻¹ * (Real.sqrt (hY.eigenvalues i))⁻¹ =
        (hY.eigenvalues i)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h0.le]
    calc Real.sqrt γ * (Real.sqrt (hY.eigenvalues i))⁻¹ *
          (Real.sqrt γ * (Real.sqrt (hY.eigenvalues i))⁻¹)
        = (Real.sqrt γ * Real.sqrt γ) * ((Real.sqrt (hY.eigenvalues i))⁻¹ *
          (Real.sqrt (hY.eigenvalues i))⁻¹) := by ring
      _ = γ * (hY.eigenvalues i)⁻¹ := by rw [e1, e2]
  · have hYr : (1 + F).map (starRingEnd ℂ) = 1 + F := by
      have h : ∀ A : Matrix ι ι ℂ, A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A :=
        fun A => rfl
      rw [h, map_add, map_one, ← h, hFr]
    rw [hHeq]
    exact cfc_real (1 + F) hY hYr f

end FSec

lemma alg21 (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    entRho k s = 2 * Real.log k - dk k s := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ha : 0 < 1 + s * ((k : ℝ) - 1) := by nlinarith
  have hb : 0 < 1 - s := by linarith
  unfold entRho dk
  simp only [Real.negMulLog]
  rw [Real.log_div ha.ne' (by positivity), Real.log_div hb.ne' (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  rw [show 1 + ((k : ℝ) - 1) * s = 1 + s * ((k : ℝ) - 1) by ring]
  field_simp
  ring

end NA

namespace EF

/-! ## numerics of the explicit parameters -/

lemma Mfin_ge : (2 : ℕ) ≤ Mfin := by unfold Mfin; norm_num

lemma Mfin_pos_R : (0 : ℝ) < Mfin := by have := Mfin_ge; positivity

lemma kr_ge (r : ℕ) (hr : 1 ≤ r) : 2 ≤ kr r := by
  unfold kr
  calc 2 ≤ Mfin := Mfin_ge
    _ = Mfin ^ 1 := (pow_one _).symm
    _ ≤ Mfin ^ r := Nat.pow_le_pow_right (by have := Mfin_ge; omega) hr

lemma kr_cast (r : ℕ) : (kr r : ℝ) = (Mfin : ℝ) ^ r := by unfold kr; push_cast; ring

lemma Ar_cast (r : ℕ) : (Ar r : ℝ) = ((Mfin : ℝ) + 9) ^ r - (Mfin : ℝ) ^ r := by
  unfold Ar
  rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) r)]
  push_cast; ring

lemma Ar_ge_one (r : ℕ) (hr : 1 ≤ r) : (1 : ℝ) ≤ Ar r := by
  rw [Ar_cast]
  have hM := Mfin_pos_R
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have h1 : ((Mfin : ℝ)) ^ s ≤ ((Mfin : ℝ) + 9) ^ s := pow_le_pow_left₀ hM.le (by linarith) s
  have h2 : (1 : ℝ) ≤ ((Mfin : ℝ) + 9) ^ s := one_le_pow₀ (by linarith)
  rw [pow_succ, pow_succ]
  nlinarith

lemma DeltaR_eq (r : ℕ) : DeltaR Mfin r = Real.sqrt (Ar r) := by
  unfold DeltaR; rw [Ar_cast]

lemma sqrtC1 : Real.sqrt C1fin = 10 ^ 4 * Real.sqrt 2 := by
  unfold C1fin
  rw [show (2 : ℝ) * 10 ^ 8 = (10 ^ 4) ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

lemma C2r_pos (r : ℕ) (hr : 1 ≤ r) : 0 < C2r r := by
  unfold C2r
  have := Ar_ge_one r hr
  have : 0 < Real.sqrt (Ar r) := Real.sqrt_pos.mpr (by linarith)
  positivity

lemma part_a1 (r : ℕ) (hr : 1 ≤ r) : Real.sqrt C1fin * DeltaR Mfin r < C2r r := by
  rw [DeltaR_eq, sqrtC1]
  unfold C2r
  have h1 := Ar_ge_one r hr
  have h2 : 0 < Real.sqrt (Ar r) := Real.sqrt_pos.mpr (by linarith)
  have h3 : 0 < Real.sqrt 2 := by positivity
  nlinarith [mul_pos h3 h2]

lemma part_a1' (r : ℕ) (hr : 1 ≤ r) : Real.sqrt (C1fin * (Ar r : ℝ)) < C2r r := by
  have := part_a1 r hr
  rw [DeltaR_eq] at this
  rw [Real.sqrt_mul (by unfold C1fin; positivity)]
  exact this

lemma Pr_ge_one (r : ℕ) : (1 : ℝ) ≤ Pr r := by
  unfold Pr
  apply one_le_pow₀
  have h0 : (0 : ℝ) ≤ Real.sqrt C1fin * (kr r : ℝ) := by positivity
  have : (0 : ℝ) ≤ (⌈Real.sqrt C1fin * (kr r : ℝ)⌉ : ℝ) := by
    have := Int.le_ceil (Real.sqrt C1fin * (kr r : ℝ))
    exact_mod_cast (Int.ceil_nonneg h0)
  have hk : (1 : ℝ) ≤ Real.sqrt C1fin * (kr r : ℝ) := by
    rw [sqrtC1]
    have : (1 : ℝ) ≤ (kr r : ℝ) := by
      have := kr_ge r; unfold kr; exact_mod_cast Nat.one_le_pow _ _ (by have := Mfin_ge; omega)
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have : (1 : ℝ) ≤ (⌈Real.sqrt C1fin * (kr r : ℝ)⌉ : ℝ) := by
    have := Int.le_ceil (Real.sqrt C1fin * (kr r : ℝ))
    linarith
  linarith

lemma theta_gt : (1 : ℝ) < thetaFin := by unfold thetaFin; norm_num

lemma log_theta_pos : 0 < Real.log thetaFin := Real.log_pos theta_gt

lemma Lr_arg_pos (r : ℕ) : 0 < Real.log (2 * Pr r / (1 / 10 ^ 6)) / (2 * Real.log thetaFin) := by
  have hP := Pr_ge_one r
  apply div_pos _ (by linarith [log_theta_pos])
  apply Real.log_pos
  rw [div_div_eq_mul_div, div_one]
  nlinarith

lemma part_a2 (r : ℕ) : 1 ≤ Lr r := by
  unfold Lr
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Lr_arg_pos r)).ne'

lemma part_a3 (r : ℕ) : Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) ≤ (1 / 10 ^ 6) / 2 := by
  have hP := Pr_ge_one r
  have hle : Real.log (2 * Pr r / (1 / 10 ^ 6)) / (2 * Real.log thetaFin) ≤ (Lr r : ℝ) := Nat.le_ceil _
  have hlt := log_theta_pos
  rw [div_le_iff₀ (by linarith)] at hle
  have hpos : 0 < 2 * Pr r / (1 / 10 ^ 6) := by positivity
  have h2 : Real.log (2 * Pr r / (1 / 10 ^ 6)) ≤ Real.log (thetaFin ^ (2 * Lr r)) := by
    rw [Real.log_pow]; push_cast; linarith
  have h3 : 2 * Pr r / (1 / 10 ^ 6) ≤ thetaFin ^ (2 * Lr r) :=
    (Real.log_le_log_iff hpos (by have := theta_gt; positivity)).mp h2
  have hθ : 0 < thetaFin ^ (2 * Lr r) := by have := theta_gt; positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hθ]
  have : 2 * Pr r / (1 / 10 ^ 6) = 2 * Pr r * 10 ^ 6 := by field_simp
  rw [this] at h3
  linarith

lemma BL_cast (M L : ℕ) (hM : 1 ≤ M) : (BL M L : ℝ) = (4 * (M : ℝ) - 1) ^ (4 * L) + 1 := by
  unfold BL; push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma part_a4 (r : ℕ) (hr : 1 ≤ r) : (BL Mfin (Lr r) : ℝ) * (kr r : ℝ) ^ (2 * Lr r) < (Qr r : ℝ) := by
  set L := Lr r
  set a : ℝ := 4 * (Mfin : ℝ) - 1 with ha
  have hM := Mfin_pos_R
  have hMge : (2 : ℝ) ≤ Mfin := by exact_mod_cast Mfin_ge
  have ha1 : 1 ≤ a := by rw [ha]; linarith
  have hk : (1 : ℝ) ≤ (kr r : ℝ) := by have := kr_ge r hr; exact_mod_cast (by omega : 1 ≤ kr r)
  set X : ℝ := (L : ℝ) * (4 * Real.logb 2 a + 2 * Real.logb 2 (kr r)) with hX
  have hX0 : 0 ≤ X := by
    have h1 : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) ha1
    have h2 : 0 ≤ Real.logb 2 (kr r) := Real.logb_nonneg (by norm_num) hk
    positivity
  have hq : qr r = 2 + ⌈X⌉₊ := by
    unfold qr; rw [hX, ha]
  have h2X : (2 : ℝ) ^ X = a ^ (4 * L) * (kr r : ℝ) ^ (2 * L) := by
    rw [hX, show (L : ℝ) * (4 * Real.logb 2 a + 2 * Real.logb 2 (kr r)) =
      Real.logb 2 a * ((4 * L : ℕ) : ℝ) + Real.logb 2 (kr r) * ((2 * L : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast, Real.rpow_natCast]
  have hceil : (2 : ℝ) ^ X ≤ (2 : ℝ) ^ (⌈X⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil X)
  have hQr : (Qr r : ℝ) = 4 * (2 : ℝ) ^ (⌈X⌉₊ : ℕ) := by
    unfold Qr; rw [hq]; push_cast; rw [pow_add]; norm_num
  rw [hQr, BL_cast Mfin L (by have := Mfin_ge; omega)]
  rw [← ha]
  have hpos : 1 ≤ a ^ (4 * L) := one_le_pow₀ ha1
  have hk2 : 1 ≤ (kr r : ℝ) ^ (2 * L) := one_le_pow₀ hk
  nlinarith

end EF

namespace EF

lemma hQ_lt (r : ℕ) (hr : 1 ≤ r) : BL Mfin (Lr r) < 2 ^ qr r := by
  have h := part_a4 r hr
  have hk : (1 : ℝ) ≤ (kr r : ℝ) ^ (2 * Lr r) := one_le_pow₀ (by have := kr_ge r hr; exact_mod_cast (by omega : 1 ≤ kr r))
  have hB : (0 : ℝ) ≤ (BL Mfin (Lr r) : ℝ) := by positivity
  have : (BL Mfin (Lr r) : ℝ) < (Qr r : ℝ) := by nlinarith
  unfold Qr at this
  exact_mod_cast this

lemma theta_inv : (10 ^ 4 : ℝ) / 10001 = thetaFin⁻¹ := by unfold thetaFin; norm_num

lemma part_b1 (r : ℕ) (hr : 1 ≤ r) :
    (Fr r).trace.re / (Qr r : ℝ) ^ (2 * r) ≤
      Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) *
        (1 + (BL Mfin (Lr r) : ℝ) / (Qr r : ℝ) *
          ((kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ)) ^ (Lr r)) := by
  have h := proposition_3 Mfin (qr r) r (Lr r) hr Mfin_ge (part_a2 r) C1fin (C2r r)
    (by unfold C1fin; norm_num) (part_a1 r hr) (hQ_lt r hr)
  have hF : Fr r = Fop (Uadd (2 ^ qr r) Mfin r) C1fin (C2r r) (Lr r) := rfl
  have hQc : (Qr r : ℝ) = (2 : ℝ) ^ qr r := by unfold Qr; push_cast; ring
  rw [hF, hQc]
  refine h.trans (le_of_eq ?_)
  have hA := Ar_ge_one r hr
  have hsA : 0 < Real.sqrt (Ar r) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have e1 : (2 * (⌈Real.sqrt C1fin * (Mfin : ℝ) ^ r⌉ : ℝ)) ^ (Mfin ^ r * (Mfin ^ r - 1)) = Pr r := by
    unfold Pr kr; push_cast; ring_nf
  have e2 : Real.sqrt C1fin * DeltaR Mfin r / C2r r = thetaFin⁻¹ := by
    rw [DeltaR_eq, sqrtC1, ← theta_inv]
    unfold C2r
    field_simp
  have e3 : (Real.sqrt (C1fin * ((Mfin : ℝ) ^ r * ((Mfin : ℝ) ^ r - 1))) / C2r r) ^ 2 =
      thetaFin⁻¹ ^ 2 * ((kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ)) := by
    have hX : 0 ≤ (Mfin : ℝ) ^ r * ((Mfin : ℝ) ^ r - 1) := by
      have : (1 : ℝ) ≤ (Mfin : ℝ) ^ r := one_le_pow₀ (by have := Mfin_ge; exact_mod_cast (by omega : 1 ≤ Mfin))
      nlinarith
    rw [div_pow, Real.sq_sqrt (mul_nonneg (by unfold C1fin; norm_num) hX), ← theta_inv, kr_cast]
    unfold C2r C1fin
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
    field_simp
  rw [e1, e2, pow_mul, pow_mul, e3, mul_pow, ← pow_mul, inv_pow]
  ring

lemma part_b2 (r : ℕ) (hr : 1 ≤ r) :
    Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) *
        (1 + (BL Mfin (Lr r) : ℝ) / (Qr r : ℝ) *
          ((kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ)) ^ (Lr r)) < 1 / 10 ^ 6 := by
  have hA := Ar_ge_one r hr
  have hk : (2 : ℝ) ≤ (kr r : ℝ) := by exact_mod_cast kr_ge r hr
  have h4 := part_a4 r hr
  have h3 := part_a3 r
  have hP := Pr_ge_one r
  have hθ : 0 < thetaFin ^ (2 * Lr r) := by have := theta_gt; positivity
  have hPθ : 0 < Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) := by positivity
  have hQ : (0 : ℝ) < (Qr r : ℝ) := by unfold Qr; positivity
  set y := (kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ) with hy
  have hy0 : 0 ≤ y := by rw [hy]; apply div_nonneg _ (by linarith); nlinarith
  have hy1 : y ≤ (kr r : ℝ) ^ 2 := by
    rw [hy, div_le_iff₀ (by linarith)]
    nlinarith
  have hyL : y ^ (Lr r) ≤ (kr r : ℝ) ^ (2 * Lr r) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hy0 hy1 _
  have hx : (BL Mfin (Lr r) : ℝ) / (Qr r : ℝ) * y ^ (Lr r) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hQ]
    have hB : (0 : ℝ) ≤ (BL Mfin (Lr r) : ℝ) := by positivity
    calc (BL Mfin (Lr r) : ℝ) * y ^ (Lr r) ≤ (BL Mfin (Lr r) : ℝ) * (kr r : ℝ) ^ (2 * Lr r) :=
          mul_le_mul_of_nonneg_left hyL hB
      _ < _ := h4
  calc _ < Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) * 2 := by
        apply mul_lt_mul_of_pos_left _ hPθ; linarith
    _ ≤ (1 / 10 ^ 6) / 2 * 2 := by linarith
    _ = 1 / 10 ^ 6 := by ring

end EF

namespace EF

open NA

/-- coordinatewise tensor product of a family of square matrices -/
def tens {r : ℕ} {τ : Type*} (Y : Fin r → Matrix τ τ ℂ) : Matrix (Fin r → τ) (Fin r → τ) ℂ :=
  fun a b => ∏ ν, Y ν (a ν) (b ν)

lemma tens_mul {r : ℕ} {τ : Type*} [Fintype τ] (Y Z : Fin r → Matrix τ τ ℂ) :
    tens Y * tens Z = tens (fun ν => Y ν * Z ν) := by
  ext a b
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.prod_mul_distrib]

lemma tens_one {r : ℕ} {τ : Type*} [DecidableEq τ] :
    tens (fun _ : Fin r => (1 : Matrix τ τ ℂ)) = 1 := by
  ext a b
  simp only [tens, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨ν, hν⟩ : ∃ ν, a ν ≠ b ν := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp [hν])

lemma tens_conjTranspose {r : ℕ} {τ : Type*} (Y : Fin r → Matrix τ τ ℂ) :
    (tens Y)ᴴ = tens (fun ν => (Y ν)ᴴ) := by
  ext a b
  simp [tens, Matrix.conjTranspose_apply]

section U
variable {Q : ℕ} [NeZero Q]

lemma Uadd_eq (M r : ℕ) (I : Fin r → Fin M) : Uadd Q M r I = tens (fun ν => Tadd Q M (I ν)) := rfl

lemma Uadd_real (M r : ℕ) (I : Fin r → Fin M) : (Uadd Q M r I).map (starRingEnd ℂ) = Uadd Q M r I := by
  ext a b
  simp only [Uadd_eq, tens, Matrix.map_apply, map_prod]
  apply Finset.prod_congr rfl; intro ν _
  have := congrFun (congrFun (Tadd_real (Q := Q) M (I ν)) (a ν)) (b ν)
  simpa only [Matrix.map_apply] using this

lemma Uadd_unitary (M r : ℕ) (I : Fin r → Fin M) :
    Uadd Q M r I ∈ Matrix.unitaryGroup (Fin r → ZMod Q × ZMod Q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Uadd_eq, Matrix.star_eq_conjTranspose, tens_conjTranspose, tens_mul]
  have : ∀ ν, Tadd Q M (I ν) * (Tadd Q M (I ν))ᴴ = 1 := by
    intro ν
    have := Tadd_unitary (Q := Q) M (I ν)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at this
    exact this
  simp only [this]
  exact tens_one

end U

lemma gamma_pos : 0 < gammaFin := by unfold gammaFin; norm_num
lemma gamma_lt : gammaFin < 1 := by unfold gammaFin; norm_num

lemma F_facts (r : ℕ) : (Fr r).PosSemidef ∧ (Fr r).map (starRingEnd ℂ) = Fr r :=
  ⟨Fop_psd _ _ _ _, Fop_real _ (fun I => Uadd_real Mfin r I) _ _ _⟩

lemma H_facts (r : ℕ) :
    (Hop gammaFin (Fr r)).PosSemidef ∧ (1 - Hop gammaFin (Fr r)).PosSemidef ∧
      Hop gammaFin (Fr r) * Hop gammaFin (Fr r) = (gammaFin : ℂ) • (1 + Fr r)⁻¹ ∧
      (Hop gammaFin (Fr r)).map (starRingEnd ℂ) = Hop gammaFin (Fr r) :=
  hop_facts (Fr r) (F_facts r).1 (F_facts r).2 gammaFin gamma_pos gamma_lt

lemma part_c (r : ℕ) : chanConj (PhiR r) = PhiR r :=
  chanConj_eq _ _ (fun I => Uadd_real Mfin r I) (H_facts r).2.2.2

lemma card_in (r : ℕ) (hr : 1 ≤ r) : 2 ≤ Fintype.card (Fin r → ZMod (Qr r) × ZMod (Qr r)) := by
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hQ : 2 ≤ Qr r := by
    unfold Qr qr
    calc 2 ≤ 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ≤ Qr r * Qr r := by nlinarith
    _ = (Qr r * Qr r) ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by nlinarith) hr

lemma card_out (r : ℕ) (hr : 1 ≤ r) : 2 ≤ Fintype.card (Fin r → Fin Mfin) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact kr_ge r hr

lemma part_d1 (r : ℕ) (hr : 1 ≤ r) :
    Real.log (kr r) - Real.log (1 + gammaFin ^ 2 *
        (C2r r / (Real.sqrt C1fin - Real.sqrt 2)) ^ 2 / (kr r : ℝ)) ≤ hmin (PhiR r) := by
  have hC1' : (2 : ℝ) < C1fin := by unfold C1fin; norm_num
  have hsq : Real.sqrt 2 < Real.sqrt C1fin := Real.sqrt_lt_sqrt (by norm_num) hC1'
  have hC2 := C2r_pos r hr
  have hC : 0 < C2r r / (Real.sqrt C1fin - Real.sqrt 2) := div_pos hC2 (by linarith)
  have hU : ∀ I, Uadd (Qr r) Mfin r I ∈ Matrix.unitaryGroup (Fin r → ZMod (Qr r) × ZMod (Qr r)) ℂ :=
    fun I => Uadd_unitary Mfin r I
  obtain ⟨hH0, hH1, _, _⟩ := H_facts r
  have h26 : ∀ W : Matrix (Fin r → Fin Mfin) (Fin r → Fin Mfin) ℂ, IsZeroDiagHerm W →
      SuperaddPerm.opNorm (Hop gammaFin (Fr r) * opA (Uadd (Qr r) Mfin r) W * Hop gammaFin (Fr r)) ≤
        C2r r / (Real.sqrt C1fin - Real.sqrt 2) * gammaFin * hsNorm W := by
    intro W hW
    have := proposition_2 (card_in r hr) (card_out r hr) (Uadd (Qr r) Mfin r) hU C1fin (C2r r) gammaFin
      hC1' hC2 gamma_pos (Lr r) (part_a2 r) W hW
    calc _ ≤ C2r r * gammaFin / (Real.sqrt C1fin - Real.sqrt 2) * hsNorm W := this
      _ = C2r r / (Real.sqrt C1fin - Real.sqrt 2) * gammaFin * hsNorm W := by ring
  have h3 := (lemma_3 (card_in r hr) (card_out r hr) (Uadd (Qr r) Mfin r) hU (Hop gammaFin (Fr r)) hH0 hH1
    (C2r r / (Real.sqrt C1fin - Real.sqrt 2)) gammaFin hC gamma_pos gamma_lt h26).2
  have hk : (Fintype.card (Fin r → Fin Mfin) : ℝ) = (kr r : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl
  rw [hk] at h3
  calc _ = Real.log (kr r) - Real.log (1 + (C2r r / (Real.sqrt C1fin - Real.sqrt 2)) ^ 2 *
        gammaFin ^ 2 / (kr r : ℝ)) := by ring_nf
    _ ≤ _ := h3

end EF

namespace EF

open NA

section reindex

variable {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma trace_sub_equiv (X : Matrix A A ℂ) (e : A' ≃ A) : (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => X i i)

lemma density_sub (ρ : Matrix A A ℂ) (e : A' ≃ A) (h : SuperaddPerm.IsDensity ρ) :
    SuperaddPerm.IsDensity (ρ.submatrix e e) :=
  ⟨(Matrix.posSemidef_submatrix_equiv e).mpr h.1, by rw [trace_sub_equiv]; exact h.2⟩

/-- `hmin` is invariant under relabelling the input basis -/
lemma hmin_reindex (Ξ : Matrix A A ℂ → Matrix B B ℂ) (e : A' ≃ A) :
    hmin (fun X : Matrix A' A' ℂ => Ξ (X.submatrix e.symm e.symm)) = hmin Ξ := by
  unfold hmin
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.submatrix e.symm e.symm, density_sub ρ e.symm hρ, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨ρ.submatrix e e, density_sub ρ e hρ, ?_⟩
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

end reindex

lemma kronMap_reindex {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B]
    (Φ Ψ : Matrix A A ℂ → Matrix B B ℂ) (e : A ≃ A') :
    QFairEx.kronMap (fun X : Matrix A' A' ℂ => Φ (X.submatrix e e)) (fun X : Matrix A' A' ℂ => Ψ (X.submatrix e e)) =
      fun Y => QFairEx.kronMap Φ Ψ (Y.submatrix (Equiv.prodCongr e e) (Equiv.prodCongr e e)) := by
  funext Y
  simp only [QFairEx.kronMap]
  have hs : ∀ (i j : A'), (Matrix.single i j (1 : ℂ)).submatrix e e = Matrix.single (e.symm i) (e.symm j) 1 :=
    fun i j => Matrix.submatrix_single_equiv e e i j 1
  simp only [hs]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro a _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro b _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro a' _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro b' _
  simp [Matrix.submatrix_apply, Equiv.prodCongr_apply]

end EF

namespace EF

open NA

lemma part_d2 (r : ℕ) (hr : 1 ≤ r) :
    hmin (QFairEx.kronMap (PhiR r) (PhiR r)) ≤
      2 * Real.log (kr r) - (r : ℝ) * dk Mfin (sPar gammaFin (1 / 10 ^ 6)) := by
  set Q := Qr r with hQdef
  have hcardD : Fintype.card (ZMod Q × ZMod Q) = Q * Q := by simp [ZMod.card]
  set e : (ZMod Q × ZMod Q) ≃ Fin (Q * Q) := Fintype.equivFinOfCardEq hcardD with he
  set σ : (Fin r → ZMod Q × ZMod Q) ≃ (Fin r → Fin (Q * Q)) := Equiv.piCongrRight (fun _ => e) with hσ
  set T' : Fin Mfin → Matrix (Fin (Q * Q)) (Fin (Q * Q)) ℂ := fun i => (Tadd Q Mfin i).submatrix e.symm e.symm
    with hT'def
  set F := Fr r with hFdef
  set H := Hop gammaFin F with hHdef
  set H' := H.submatrix σ.symm σ.symm with hH'def
  set F' := F.submatrix σ.symm σ.symm with hF'def
  obtain ⟨hH0, hH1, hHH, hHr⟩ := H_facts r
  obtain ⟨hF0, hFr⟩ := F_facts r
  -- reindexing helpers
  have R_mul : ∀ X Y : Matrix (Fin r → ZMod Q × ZMod Q) (Fin r → ZMod Q × ZMod Q) ℂ,
      X.submatrix σ.symm σ.symm * Y.submatrix σ.symm σ.symm = (X * Y).submatrix σ.symm σ.symm :=
    fun X Y => Matrix.submatrix_mul_equiv X Y σ.symm σ.symm σ.symm
  have R_one : (1 : Matrix (Fin r → ZMod Q × ZMod Q) (Fin r → ZMod Q × ZMod Q) ℂ).submatrix σ.symm σ.symm = 1 :=
    Matrix.submatrix_one_equiv σ.symm
  have R_sub : ∀ X Y : Matrix (Fin r → ZMod Q × ZMod Q) (Fin r → ZMod Q × ZMod Q) ℂ,
      X.submatrix σ.symm σ.symm - Y.submatrix σ.symm σ.symm = (X - Y).submatrix σ.symm σ.symm := by
    intro X Y; ext a b; simp
  have R_add : ∀ X Y : Matrix (Fin r → ZMod Q × ZMod Q) (Fin r → ZMod Q × ZMod Q) ℂ,
      X.submatrix σ.symm σ.symm + Y.submatrix σ.symm σ.symm = (X + Y).submatrix σ.symm σ.symm := by
    intro X Y; ext a b; simp
  have hU' : ∀ I, tensorFam T' I = (Uadd Q Mfin r I).submatrix σ.symm σ.symm := by
    intro I; ext a b
    simp [tensorFam, hT'def, Uadd, hσ, Matrix.submatrix_apply, Equiv.piCongrRight]
  have key : ∀ Y, chanPhi (tensorFam T') H' (Y.submatrix σ.symm σ.symm) = PhiR r Y := by
    intro Y; ext I J
    simp only [chanPhi, PhiR, hU', hH'def]
    rw [Matrix.conjTranspose_submatrix, R_mul, R_mul, R_mul, R_mul, trace_sub_equiv,
      R_mul H H, ← R_one, R_sub, R_mul, trace_sub_equiv]
  have hΦ' : chanPhi (tensorFam T') H' = fun X => PhiR r (X.submatrix σ σ) := by
    funext X
    have := key (X.submatrix σ σ)
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at this
    exact this
  have hconj : chanConj (fun X : Matrix (Fin r → Fin (Q * Q)) (Fin r → Fin (Q * Q)) ℂ => PhiR r (X.submatrix σ σ)) =
      fun X => PhiR r (X.submatrix σ σ) := by
    funext X
    have := congrFun (part_c r) (X.submatrix σ σ)
    simp only [chanConj] at this ⊢
    rw [Matrix.submatrix_map]
    exact this
  -- corollary 1
  have hd : 2 ≤ Q * Q := by
    have : 2 ≤ Q := by
      rw [hQdef]; unfold Qr qr
      calc 2 ≤ 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hT' : ∀ i, T' i ∈ Matrix.unitaryGroup (Fin (Q * Q)) ℂ := by
    intro i
    have h := Tadd_unitary (Q := Q) Mfin i
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h ⊢
    simp only [hT'def, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]
  have hH0' : H'.PosSemidef := (Matrix.posSemidef_submatrix_equiv σ.symm).mpr hH0
  have hF0' : F'.PosSemidef := (Matrix.posSemidef_submatrix_equiv σ.symm).mpr hF0
  have hHF' : H' * H' = (gammaFin : ℂ) • (1 + F')⁻¹ := by
    have e1 : 1 + F' = (1 + F).submatrix σ.symm σ.symm := by rw [hF'def, ← R_add, R_one]
    rw [e1, Matrix.inv_submatrix_equiv, hH'def, R_mul, hHH]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.smul_apply]
    rfl
  have htr' : F'.trace.re / ((Q * Q : ℕ) : ℝ) ^ r ≤ 1 / 10 ^ 6 := by
    rw [hF'def, trace_sub_equiv]
    have h1 := part_b1 r hr
    have h2 := part_b2 r hr
    have e1 : ((Q * Q : ℕ) : ℝ) ^ r = (Qr r : ℝ) ^ (2 * r) := by
      rw [hQdef]; push_cast; rw [pow_mul]; ring
    rw [e1]
    linarith
  have hc := corollary_1 (Q * Q) Mfin r hd Mfin_ge hr T' hT' H' F' hH0' gammaFin (1 / 10 ^ 6) hF0'
    gamma_pos gamma_lt (by norm_num) hHF' htr'
  have hmain := hc.1.trans hc.2
  rw [hΦ', hconj, kronMap_reindex] at hmain
  have hre := hmin_reindex (QFairEx.kronMap (PhiR r) (PhiR r)) (Equiv.prodCongr σ σ).symm
  simp only [Equiv.symm_symm] at hre
  rw [hre] at hmain
  -- arithmetic
  have hs0 : 0 < sPar gammaFin (1 / 10 ^ 6) := by unfold sPar; have := gamma_pos; positivity
  have hs1 : sPar gammaFin (1 / 10 ^ 6) < 1 := by
    unfold sPar gammaFin
    rw [div_lt_one (by positivity)]
    norm_num
  rw [alg21 Mfin Mfin_ge _ hs0 hs1] at hmain
  have hlog : Real.log (kr r) = (r : ℝ) * Real.log Mfin := by
    rw [kr_cast, Real.log_pow]
  rw [hlog]
  calc _ ≤ (r : ℝ) * (2 * Real.log Mfin - dk Mfin (sPar gammaFin (1 / 10 ^ 6))) := hmain
    _ = _ := by ring

end EF

open EF in
/-- Estimates for the explicit family `Φ_r` (Proof of the main theorem, Eqs. (66)-(68)),
arXiv:2609.26743v2, Supplement pp. 12-13. -/
theorem solution (r : ℕ) (hr : 1 ≤ r) :
    (Real.sqrt (C1fin * (Ar r : ℝ)) < C2r r ∧ 1 ≤ Lr r ∧
      Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) ≤ (1 / 10 ^ 6) / 2 ∧
      (BL Mfin (Lr r) : ℝ) * (kr r : ℝ) ^ (2 * Lr r) < (Qr r : ℝ)) ∧
    ((Fr r).trace.re / (Qr r : ℝ) ^ (2 * r) ≤
        Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) *
          (1 + (BL Mfin (Lr r) : ℝ) / (Qr r : ℝ) *
            ((kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ)) ^ (Lr r)) ∧
      Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) *
          (1 + (BL Mfin (Lr r) : ℝ) / (Qr r : ℝ) *
            ((kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ)) ^ (Lr r)) < 1 / 10 ^ 6) ∧
    chanConj (PhiR r) = PhiR r ∧
    (Real.log (kr r) - Real.log (1 + gammaFin ^ 2 *
        (C2r r / (Real.sqrt C1fin - Real.sqrt 2)) ^ 2 / (kr r : ℝ)) ≤ hmin (PhiR r) ∧
      hmin (QFairEx.kronMap (PhiR r) (PhiR r)) ≤
        2 * Real.log (kr r) - (r : ℝ) * dk Mfin (sPar gammaFin (1 / 10 ^ 6))) :=
  ⟨⟨part_a1' r hr, part_a2 r, part_a3 r, part_a4 r hr⟩, ⟨part_b1 r hr, part_b2 r hr⟩, part_c r,
    ⟨part_d1 r hr, part_d2 r hr⟩⟩
