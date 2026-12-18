-- Prove2me | solution 1 for SuperaddPerm.theorem_4_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:12:25.64691+00:00
-- url     : https://prove2.me/submissions/74d33327-b633-4f48-85d2-5deee2718a9d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4c.hex_c7.Thm_SuperaddPerm_lemma_4_2
import Theorems.hex_8e.hex_24.Thm_DerandSq_theorem_2_14

set_option autoImplicit false

open SuperaddPerm
open Matrix
open scoped InnerProductSpace Pointwise
open Filter Topology

namespace W3T45

section Adj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma ampOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : ι => H)) (a : ι) :
    (ampOp A T x) a = ∑ b, A a b • T (x b) := by
  simp [ampOp, Finset.sum_apply, Pi.single_apply]

lemma inner_ampOp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (T : H →L[ℂ] H)
    (x y : PiLp 2 (fun _ : ι => H)) :
    ⟪ampOp A T x, y⟫_ℂ = ⟪x, ampOp Aᴴ (ContinuousLinearMap.adjoint T) y⟫_ℂ := by
  simp only [PiLp.inner_apply, ampOp_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp

lemma star_ampOp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (T : H →L[ℂ] H) :
    star (ampOp A T) = ampOp Aᴴ (star T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_ampOp]
  simp

lemma star_list_prod' {R : Type*} [Monoid R] [StarMul R] (l : List R) :
    star l.prod = (l.map star).reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, star_mul, ih]

lemma star_wordOp {Θ : Type*} [DecidableEq Θ] (W : Θ → H →L[ℂ] H) (w : FreeGroup Θ) :
    star (wordOp W w) = wordOp W w⁻¹ := by
  unfold wordOp
  rw [star_list_prod', FreeGroup.toWord_inv, FreeGroup.invRev]
  simp only [List.map_reverse, List.map_map]
  congr 2
  apply List.map_congr_left
  intro p _
  rcases p with ⟨θ, b⟩
  cases b <;> simp

lemma isSelfAdjoint_eval {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ]
    (p : GPoly ι Θ) (hp : p.IsSelfAdjoint) (W : Θ → H →L[ℂ] H) :
    IsSelfAdjoint (p.eval W) := by
  unfold IsSelfAdjoint GPoly.eval
  erw [star_sum]
  simp only [star_ampOp, star_wordOp]
  refine Finset.sum_nbij' (fun w => w⁻¹) (fun w => w⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finsupp.mem_support_iff] at hw ⊢
    rw [hp w]
    intro h
    apply hw
    have := congrArg Matrix.conjTranspose h
    simpa using this
  · intro w hw
    simp only [Finsupp.mem_support_iff] at hw ⊢
    rw [hp w]
    intro h
    apply hw
    have := congrArg Matrix.conjTranspose h
    simpa using this
  · intro w _; simp
  · intro w _; simp
  · intro w _
    rw [← hp w]

end Adj


section Reidx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Reindex the coefficient matrices of a group polynomial along `e : ι ≃ κ`. -/
noncomputable def reidx {ι κ Θ : Type*} (e : ι ≃ κ) (p : GPoly ι Θ) : GPoly κ Θ :=
  Finsupp.mapRange (fun B => Matrix.reindex e e B) (by simp) p

lemma reidx_apply {ι κ Θ : Type*} (e : ι ≃ κ) (p : GPoly ι Θ) (w : FreeGroup Θ) :
    reidx e p w = Matrix.reindex e e (p w) := by
  simp [reidx]

lemma reidx_support {ι κ Θ : Type*} (e : ι ≃ κ) (p : GPoly ι Θ) :
    (reidx e p).support = p.support := by
  ext w
  simp only [Finsupp.mem_support_iff, reidx_apply, ne_eq]
  constructor
  · intro h h'; apply h; rw [h']; simp
  · intro h h'; apply h
    have := congrArg (Matrix.reindex e e).symm h'
    simpa using this

/-- The isometric reindexing `ℓ²(ι; H) ≃ ℓ²(κ; H)`. -/
noncomputable def piE {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    PiLp 2 (fun _ : ι => H) ≃L[ℂ] PiLp 2 (fun _ : κ => H) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ H e).toContinuousLinearEquiv

omit [CompleteSpace H] in
lemma ampOp_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (B : Matrix ι ι ℂ) (T : H →L[ℂ] H) :
    ampOp (Matrix.reindex e e B) T = (piE (H := H) e).conjContinuousAlgEquiv (ampOp B T) := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  simp only [piE, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply, ampOp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [Equiv.piCongrLeft'_apply]
  change _ = (ampOp B T _) (e.symm a)
  rw [ampOp_apply, ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Equiv.piCongrLeft'_apply]

lemma eval_reidx {ι κ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ) (W : Θ → H →L[ℂ] H) :
    (reidx e p).eval W = (piE (H := H) e).conjContinuousAlgEquiv (p.eval W) := by
  unfold GPoly.eval
  rw [reidx_support, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [reidx_apply, ampOp_reindex]

lemma spectrum_reidx {ι κ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ) (W : Θ → H →L[ℂ] H) :
    spectrum ℝ ((reidx e p).eval W) = spectrum ℝ (p.eval W) := by
  rw [eval_reidx]
  exact AlgEquiv.spectrum_eq
    (((piE (H := H) e).conjContinuousAlgEquiv.toAlgEquiv).restrictScalars ℝ) (p.eval W)

lemma frob_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (B : Matrix ι ι ℂ) :
    frob (Matrix.reindex e e B) = frob B := by
  unfold frob
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  simp

lemma isSelfAdjoint_reidx {ι κ Θ : Type*} [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ)
    (hp : p.IsSelfAdjoint) : (reidx e p).IsSelfAdjoint := by
  intro w
  rw [reidx_apply, reidx_apply, hp w]
  simp [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]

lemma degree_reidx {ι κ Θ : Type*} [DecidableEq Θ] (e : ι ≃ κ) (p : GPoly ι Θ) :
    (reidx e p).degree = p.degree := by
  unfold GPoly.degree
  rw [reidx_support]

end Reidx

section PA

variable {k m ℓ : ℕ}

lemma pA_apply (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (w : FreeGroup (Theta k m)) :
    pA q R A w = ∑ ξ, ∑ η,
      if (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w then Ccoef q R ξ η A else 0 := by
  simp [pA, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma Ahat_conjTranspose (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    (Ahat m ℓ A)ᴴ = Ahat m ℓ A := by
  ext x y
  simp only [Ahat, conjTranspose_apply]
  by_cases h : x.2 = y.2
  · rw [if_pos h.symm, if_pos h]
    have := congrFun (congrFun hA x.1) y.1
    rw [conjTranspose_apply] at this
    exact this
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma Ccoef_swap (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (ξ η : Theta k m)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    Ccoef q R η ξ A = (Ccoef q R ξ η A)ᴴ := by
  ext g g'
  simp only [Ccoef, conjTranspose_apply]
  have h : ((Vmat R ξ)ᴴ * Ahat m ℓ A * Vmat R η)ᴴ = (Vmat R η)ᴴ * Ahat m ℓ A * Vmat R ξ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Ahat_conjTranspose A hA, Matrix.mul_assoc]
  rw [← h, conjTranspose_apply]

lemma pA_selfAdjoint (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) : (pA q R A).IsSelfAdjoint := by
  intro w
  rw [pA_apply, pA_apply, conjTranspose_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hiff : (FreeGroup.of η)⁻¹ * FreeGroup.of ξ = w⁻¹ ↔
      (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w := by
    constructor
    · intro h
      have := congrArg (fun x => x⁻¹) h
      simpa [_root_.mul_inv_rev] using this
    · intro h
      rw [← h]
      simp [_root_.mul_inv_rev]
  by_cases h : (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w
  · rw [if_pos (hiff.2 h), if_pos h, Ccoef_swap q R ξ η A hA]
  · rw [if_neg (mt hiff.1 h), if_neg h, conjTranspose_zero]

lemma pA_degree (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) : (pA q R A).degree ≤ 2 := by
  unfold GPoly.degree
  apply Finset.sup_le
  intro w hw
  rw [Finsupp.mem_support_iff, pA_apply] at hw
  have hex : ∃ ξ η, (if (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w then Ccoef q R ξ η A
      else 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw
    exact Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun η _ => hcon ξ η
  obtain ⟨ξ, η, hne⟩ := hex
  by_cases h : (FreeGroup.of ξ)⁻¹ * FreeGroup.of η = w
  · rw [← h]
    calc FreeGroup.norm ((FreeGroup.of ξ)⁻¹ * FreeGroup.of η)
        ≤ FreeGroup.norm (FreeGroup.of ξ)⁻¹ + FreeGroup.norm (FreeGroup.of η) :=
          FreeGroup.norm_mul_le _ _
      _ = 2 := by rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of, FreeGroup.norm_of]
  · rw [if_neg h] at hne
    exact absurd rfl hne

end PA

section Aux

/-- `Gidx k m q ℓ ≃ [k] × [k] × [q] × [m] × [ℓ]`. -/
def gEquiv (k m q ℓ : ℕ) (hqm : q ≤ m) :
    Gidx k m q ℓ ≃ Fin k × Fin k × Fin q × Fin m × Fin ℓ where
  toFun x := (x.1.1, x.1.2.1, ⟨x.1.2.2.1.val, x.2⟩, x.1.2.2.2.1, x.1.2.2.2.2)
  invFun y := ⟨(y.1, y.2.1, Fin.castLE hqm y.2.2.1, y.2.2.2.1, y.2.2.2.2), by
    show (Fin.castLE hqm y.2.2.1).val < q
    simp⟩
  left_inv x := by
    rcases x with ⟨⟨a, b, c, d, e⟩, h⟩
    apply Subtype.ext
    simp [Fin.ext_iff]
  right_inv y := by
    rcases y with ⟨a, b, c, d, e⟩
    simp [Fin.ext_iff]

lemma card_Gidx (k m q ℓ : ℕ) (hqm : q ≤ m) :
    Fintype.card (Gidx k m q ℓ) = k ^ 2 * q * m * ℓ := by
  rw [Fintype.card_congr (gEquiv k m q ℓ hqm)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

lemma ell_pos {k m ℓ : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (hR : IsPhaseFamily R) : 1 ≤ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h
    have := hR.2 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)
      (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)
    simp [ntr] at this
  · exact h

lemma onesVec_ne_zero (N : ℕ) (hN : 1 ≤ N) : StrongConv.onesVec N ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℂ (Fin N) => v ⟨0, by omega⟩) h
  simp [StrongConv.onesVec] at this

lemma onesPerp_nontrivial (N : ℕ) (hN : 2 ≤ N) : Nontrivial (StrongConv.OnesPerp N) := by
  haveI : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = (N - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
  have h := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℂ) (n := N - 1)
    (onesVec_ne_zero N (by omega))
  apply Module.nontrivial_of_finrank_pos (R := ℂ)
  rw [StrongConv.OnesPerp, h]
  omega

lemma l2_nontrivial (G : Type*) [DecidableEq G] [Group G] : Nontrivial (L2G G) := by
  refine ⟨⟨deltaG (1 : G), 0, ?_⟩⟩
  intro h
  have := congrArg (fun f : L2G G => f 1) h
  simp [deltaG] at this

lemma piLp_nontrivial {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [Nontrivial E] : Nontrivial (PiLp 2 (fun _ : ι => E)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  refine ⟨⟨WithLp.toLp 2 (fun _ => x), 0, ?_⟩⟩
  intro h
  have := congrArg (fun v : PiLp 2 (fun _ : ι => E) => v i) h
  simp at this
  exact hx this

lemma spec_nonempty_bdd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    (spectrum ℝ T).Nonempty ∧ Bornology.IsBounded (spectrum ℝ T) := by
  refine ⟨ContinuousFunctionalCalculus.spectrum_nonempty T hT, ?_⟩
  exact (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) T).isBounded

lemma sSup_le_sSup_add_hd {s t : Set ℝ} (hs : s.Nonempty) (ht : t.Nonempty) (htb : BddAbove t)
    (fin : Metric.hausdorffEDist s t ≠ ⊤) : sSup s ≤ sSup t + Metric.hausdorffDist s t := by
  apply csSup_le hs
  intro x hx
  have h1 : Metric.infDist x t ≤ Metric.hausdorffDist s t :=
    Metric.infDist_le_hausdorffDist_of_mem hx fin
  have h2 : x - sSup t ≤ Metric.infDist x t := by
    rw [Metric.le_infDist ht]
    intro y hy
    have : y ≤ sSup t := le_csSup htb hy
    rw [Real.dist_eq]
    calc x - sSup t ≤ x - y := by linarith
      _ ≤ |x - y| := le_abs_self _
  linarith

lemma abs_sSup_sub_le {s t : Set ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (hsb : Bornology.IsBounded s) (htb : Bornology.IsBounded t) {δ : ℝ}
    (h : Metric.hausdorffDist s t ≤ δ) : |sSup s - sSup t| ≤ δ := by
  have fin : Metric.hausdorffEDist s t ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hsb htb
  have fin' : Metric.hausdorffEDist t s ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]; exact fin
  have a1 := sSup_le_sSup_add_hd hs ht htb.bddAbove fin
  have a2 := sSup_le_sSup_add_hd ht hs hsb.bddAbove fin'
  rw [Metric.hausdorffDist_comm] at a2
  rw [abs_le]
  constructor <;> linarith

end Aux

section Lin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma ampOp_add {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (T : H →L[ℂ] H) :
    ampOp (A + B) T = ampOp A T + ampOp B T := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  simp only [_root_.add_apply, PiLp.add_apply, ampOp_apply, Matrix.add_apply,
    add_smul, Finset.sum_add_distrib]

omit [CompleteSpace H] in
lemma ampOp_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (T : H →L[ℂ] H) :
    ampOp (0 : Matrix ι ι ℂ) T = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  simp [ampOp_apply]

omit [CompleteSpace H] in
lemma ampOp_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Matrix ι ι ℂ)
    (T : H →L[ℂ] H) : ampOp (c • A) T = c • ampOp A T := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  simp [ampOp_apply, Finset.smul_sum, smul_smul]

omit [CompleteSpace H] in
lemma ampOp_one_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) :
    ampOp (c • (1 : Matrix ι ι ℂ)) (1 : H →L[ℂ] H) = c • (1 : PiLp 2 (fun _ : ι => H) →L[ℂ] _) := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  simp [ampOp_apply, Matrix.one_apply]

lemma eval_eq_sum {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ] (P : GPoly ι Θ)
    (W : Θ → H →L[ℂ] H) : P.eval W = P.sum (fun w B => ampOp B (wordOp W w)) := rfl

lemma eval_add {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ] (P Q : GPoly ι Θ)
    (W : Θ → H →L[ℂ] H) : (P + Q).eval W = P.eval W + Q.eval W := by
  rw [eval_eq_sum, eval_eq_sum, eval_eq_sum]
  exact Finsupp.sum_add_index' (fun w => ampOp_zero _) (fun w A B => ampOp_add A B _)

lemma eval_smul {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ] (c : ℂ)
    (P : GPoly ι Θ) (W : Θ → H →L[ℂ] H) : (c • P).eval W = c • P.eval W := by
  rw [eval_eq_sum, eval_eq_sum, Finsupp.sum_smul_index' (fun w => ampOp_zero _),
    Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact ampOp_smul c (P w) _

lemma eval_neg {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ]
    (P : GPoly ι Θ) (W : Θ → H →L[ℂ] H) : (-P).eval W = -P.eval W := by
  have := eval_smul (-1 : ℂ) P W
  rw [neg_one_smul] at this
  rw [this]
  exact neg_one_smul ℂ (P.eval W)

lemma eval_sub {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ] (P Q : GPoly ι Θ)
    (W : Θ → H →L[ℂ] H) : (P - Q).eval W = P.eval W - Q.eval W := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

lemma wordOp_one {Θ : Type*} [DecidableEq Θ] (W : Θ → H →L[ℂ] H) :
    wordOp W (1 : FreeGroup Θ) = 1 := by
  simp [wordOp]

lemma eval_single_one {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ] (c : ℂ)
    (W : Θ → H →L[ℂ] H) :
    GPoly.eval (Finsupp.single (1 : FreeGroup Θ) (c • (1 : Matrix ι ι ℂ)) : GPoly ι Θ) W =
      c • (1 : PiLp 2 (fun _ : ι => H) →L[ℂ] _) := by
  rw [eval_eq_sum, Finsupp.sum_single_index (ampOp_zero _), wordOp_one, ampOp_one_smul]

end Lin

section PALin

variable {k m ℓ : ℕ}

lemma Ahat_sub (A B : Matrix (Fin k) (Fin k) ℂ) :
    Ahat m ℓ (A - B) = Ahat m ℓ A - Ahat m ℓ B := by
  ext x y
  simp only [Ahat, Matrix.sub_apply]
  split_ifs <;> simp

lemma Ahat_smul (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    Ahat m ℓ (c • A) = c • Ahat m ℓ A := by
  ext x y
  simp only [Ahat, Matrix.smul_apply]
  split_ifs <;> simp

lemma Ccoef_sub (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (ξ η : Theta k m)
    (A B : Matrix (Fin k) (Fin k) ℂ) :
    Ccoef q R ξ η (A - B) = Ccoef q R ξ η A - Ccoef q R ξ η B := by
  ext g g'
  simp only [Ccoef, Matrix.sub_apply, Ahat_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma Ccoef_smul (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (ξ η : Theta k m)
    (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    Ccoef q R ξ η (c • A) = c • Ccoef q R ξ η A := by
  ext g g'
  simp only [Ccoef, Matrix.smul_apply, Ahat_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma pA_sub (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (A B : Matrix (Fin k) (Fin k) ℂ) : pA q R (A - B) = pA q R A - pA q R B := by
  simp only [pA, Ccoef_sub, Finsupp.single_sub, Finset.sum_sub_distrib]

lemma pA_smul (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) : pA q R (c • A) = c • pA q R A := by
  simp only [pA, Ccoef_smul, Finsupp.smul_single, Finset.smul_sum]

end PALin

section Norms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma norm_ampOp_le {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (T : H →L[ℂ] H) :
    ‖ampOp B T‖ ≤ (∑ a, ∑ b, ‖B a b‖) * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : ∀ a b, ‖((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.single ℂ (fun _ : ι => H) a).comp
        (T.comp (PiLp.proj 2 (fun _ : ι => H) b)))) x‖ ≤ ‖T‖ * ‖x‖ := by
    intro a b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.single_apply, PiLp.proj_apply]
    rw [PiLp.norm_toLp_single]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x b)
      (norm_nonneg _))
  unfold ampOp
  simp only [_root_.sum_apply, ContinuousLinearMap.smul_apply]
  calc ‖∑ a, ∑ b, B a b • ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.single ℂ (fun _ : ι => H) a).comp
        (T.comp (PiLp.proj 2 (fun _ : ι => H) b)))) x‖
      ≤ ∑ a, ∑ b, ‖B a b‖ * (‖T‖ * ‖x‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (h1 a b) (norm_nonneg _)
    _ = (∑ a, ∑ b, ‖B a b‖) * ‖T‖ * ‖x‖ := by
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]

omit [CompleteSpace H] in
lemma norm_list_prod_le {l : List (H →L[ℂ] H)} (hl : ∀ T ∈ l, ‖T‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil =>
    simp only [List.prod_nil]
    exact ContinuousLinearMap.norm_id_le
  | cons a l ih =>
    rw [List.prod_cons]
    refine (norm_mul_le _ _).trans ?_
    have ha := hl a (List.mem_cons_self)
    have hl' := ih (fun T hT => hl T (List.mem_cons_of_mem _ hT))
    nlinarith [norm_nonneg a, norm_nonneg l.prod]

lemma norm_wordOp_le {Θ : Type*} [DecidableEq Θ] (W : Θ → H →L[ℂ] H) (hW : ∀ θ, ‖W θ‖ ≤ 1)
    (w : FreeGroup Θ) : ‖wordOp W w‖ ≤ 1 := by
  unfold wordOp
  apply norm_list_prod_le
  intro T hT
  rw [List.mem_map] at hT
  obtain ⟨⟨θ, b⟩, _, rfl⟩ := hT
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, norm_star]; exact hW θ
  · simp only [↓reduceIte]; exact hW θ

lemma norm_eval_le {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ] (P : GPoly ι Θ)
    (W : Θ → H →L[ℂ] H) (hW : ∀ θ, ‖W θ‖ ≤ 1) :
    ‖P.eval W‖ ≤ ∑ w ∈ P.support, ∑ a, ∑ b, ‖P w a b‖ := by
  unfold GPoly.eval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  refine (norm_ampOp_le _ _).trans ?_
  have := norm_wordOp_le W hW w
  have h0 : 0 ≤ ∑ a, ∑ b, ‖P w a b‖ := by positivity
  nlinarith

lemma entry_le_frob {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (a b : ι) : ‖B a b‖ ≤ frob B := by
  unfold frob
  apply Real.le_sqrt_of_sq_le
  have h1 : ‖B a b‖ ^ 2 ≤ ∑ j, ‖B a j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖B a j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ j, ‖B a j‖ ^ 2 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖B i j‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ a)
  linarith

lemma norm_eval_le_frob {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ]
    (P : GPoly ι Θ) (W : Θ → H →L[ℂ] H) (hW : ∀ θ, ‖W θ‖ ≤ 1) (F : ℝ)
    (hF : ∀ w, frob (P w) ≤ F) (S : ℕ) (hS : P.support.card ≤ S) :
    ‖P.eval W‖ ≤ S * (Fintype.card ι ^ 2 * F) := by
  have hF0 : 0 ≤ F := (Real.sqrt_nonneg _).trans (hF 1)
  refine (norm_eval_le P W hW).trans ?_
  have hw : ∀ w, ∑ a, ∑ b, ‖P w a b‖ ≤ Fintype.card ι ^ 2 * F := by
    intro w
    calc ∑ a, ∑ b, ‖P w a b‖ ≤ ∑ a : ι, ∑ b : ι, F :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (entry_le_frob _ a b).trans (hF w)
      _ = Fintype.card ι ^ 2 * F := by simp [Finset.sum_const, Finset.card_univ]; ring
  calc ∑ w ∈ P.support, ∑ a, ∑ b, ‖P w a b‖ ≤ ∑ w ∈ P.support, (Fintype.card ι ^ 2 * F : ℝ) :=
        Finset.sum_le_sum fun w _ => hw w
    _ = P.support.card * (Fintype.card ι ^ 2 * F) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ S * (Fintype.card ι ^ 2 * F) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

end Norms

section PAsupp

variable {k m ℓ : ℕ}

lemma pA_support_card (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) : (pA q R A).support.card ≤ Fintype.card (Theta k m) ^ 2 := by
  have hsub : (pA q R A).support ⊆ (Finset.univ ×ˢ Finset.univ).image
      (fun x : Theta k m × Theta k m => (FreeGroup.of x.1)⁻¹ * FreeGroup.of x.2) := by
    intro w hw
    rw [Finsupp.mem_support_iff, pA_apply] at hw
    by_contra hcon
    apply hw
    refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun η _ => ?_
    rw [if_neg]
    intro h
    apply hcon
    exact Finset.mem_image.2 ⟨(ξ, η), by simp, h⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_image_le.trans ?_
  simp [sq]

end PAsupp

section Weyl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

lemma maxSpec_le_add (X Y : E →L[ℂ] E) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    maxSpec X ≤ maxSpec Y + ‖X - Y‖ := by
  obtain ⟨hXn, -⟩ := spec_nonempty_bdd X hX
  obtain ⟨-, hYb⟩ := spec_nonempty_bdd Y hY
  have h1 : Y ≤ algebraMap ℝ (E →L[ℂ] E) (maxSpec Y) := by
    rw [le_algebraMap_iff_spectrum_le hY]
    intro x hx
    exact le_csSup hYb.bddAbove hx
  have h2 : X - Y ≤ algebraMap ℝ (E →L[ℂ] E) ‖X - Y‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (hX.sub hY)
  have h3 : X ≤ algebraMap ℝ (E →L[ℂ] E) (maxSpec Y + ‖X - Y‖) := by
    rw [map_add]
    calc X = Y + (X - Y) := by abel
      _ ≤ _ := add_le_add h1 h2
  rw [le_algebraMap_iff_spectrum_le hX] at h3
  exact csSup_le hXn h3

lemma abs_maxSpec_sub_le (X Y : E →L[ℂ] E) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    |maxSpec X - maxSpec Y| ≤ ‖X - Y‖ := by
  have a1 := maxSpec_le_add X Y hX hY
  have a2 := maxSpec_le_add Y X hY hX
  rw [norm_sub_rev] at a2
  rw [abs_le]
  constructor <;> linarith

/-- For self-adjoint `X` with `‖X‖ ≤ c`, `‖X + c‖ = λ_max(X) + c`. -/
lemma norm_add_const_eq (X : E →L[ℂ] E) (hX : IsSelfAdjoint X) (c : ℝ) (hc : ‖X‖ ≤ c) :
    ‖X + algebraMap ℝ (E →L[ℂ] E) c‖ = maxSpec X + c := by
  obtain ⟨hXn, hXb⟩ := spec_nonempty_bdd X hX
  set Y := X + algebraMap ℝ (E →L[ℂ] E) c with hYdef
  have hYsa : IsSelfAdjoint Y := hX.add (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all c))
  have hY0 : 0 ≤ Y := by
    have h1 : -X ≤ algebraMap ℝ (E →L[ℂ] E) ‖-X‖ := IsSelfAdjoint.le_algebraMap_norm_self hX.neg
    rw [norm_neg] at h1
    have h2 : algebraMap ℝ (E →L[ℂ] E) ‖X‖ ≤ algebraMap ℝ (E →L[ℂ] E) c :=
      algebraMap_le_algebraMap.mpr hc
    rw [hYdef]
    have := h1.trans h2
    rw [← sub_nonneg] at this
    rw [sub_neg_eq_add, add_comm] at this
    exact this
  have hspec : spectrum ℝ Y = spectrum ℝ X + ({c} : Set ℝ) := by
    rw [spectrum.add_singleton_eq]
  have hmax : maxSpec Y = maxSpec X + c := by
    unfold maxSpec
    rw [hspec, csSup_add hXn hXb.bddAbove (Set.singleton_nonempty c) (bddAbove_singleton),
      csSup_singleton]
  rw [← hmax]
  obtain ⟨hYn, hYb⟩ := spec_nonempty_bdd Y hYsa
  have hmem : ‖Y‖ ∈ spectrum ℝ Y := CStarAlgebra.norm_mem_spectrum_of_nonneg hY0
  have hle : ∀ y ∈ spectrum ℝ Y, y ≤ ‖Y‖ := by
    intro y hy
    have := spectrum.subset_closedBall_norm (𝕜 := ℝ) Y hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact (le_abs_self y).trans this
  unfold maxSpec
  exact (IsGreatest.csSup_eq ⟨hmem, hle⟩).symm

end Weyl

section Lip

variable {k m ℓ : ℕ}

lemma opNorm_smul {n : ℕ} (c : ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    opNorm (c • D) = ‖c‖ * opNorm D := by
  unfold opNorm
  rw [map_smul, norm_smul]

lemma opNorm_nonneg {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ opNorm D := norm_nonneg _

lemma eq_zero_of_opNorm {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (h : opNorm D = 0) : D = 0 := by
  unfold opNorm at h
  rw [norm_eq_zero] at h
  have : Matrix.toEuclideanCLM (𝕜 := ℂ) D = Matrix.toEuclideanCLM (𝕜 := ℂ) 0 := by
    rw [h, map_zero]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).injective this

lemma frob_smul {ι : Type*} [Fintype ι] (c : ℂ) (B : Matrix ι ι ℂ) :
    frob (c • B) = ‖c‖ * frob B := by
  unfold frob
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have : ∑ x : ι, ∑ y : ι, ‖c‖ ^ 2 * ‖B x y‖ ^ 2 = ‖c‖ ^ 2 * ∑ x : ι, ∑ y : ι, ‖B x y‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma frob_zero {ι : Type*} [Fintype ι] : frob (0 : Matrix ι ι ℂ) = 0 := by
  simp [frob]

lemma pA_zero (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) :
    pA q R (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
  have := pA_smul q R (0 : ℂ) (0 : Matrix (Fin k) (Fin k) ℂ)
  simpa using this

lemma isHermitian_real_smul {n : ℕ} (r : ℝ) (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian) :
    ((r : ℂ) • D).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hD.eq]
  simp

lemma frob_pA_le (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (R0 : ℝ) (hR0 : 0 ≤ R0)
    (h3 : ∀ A : Matrix (Fin k) (Fin k) ℂ, A.IsHermitian → opNorm A ≤ 1 →
      ∀ w, frob (pA q R A w) ≤ R0)
    (D : Matrix (Fin k) (Fin k) ℂ) (hD : D.IsHermitian) (w : FreeGroup (Theta k m)) :
    frob (pA q R D w) ≤ R0 * opNorm D := by
  by_cases hd : opNorm D = 0
  · rw [hd, eq_zero_of_opNorm D hd, pA_zero]
    simp [frob_zero]
  · have hdpos : 0 < opNorm D := lt_of_le_of_ne (opNorm_nonneg D) (Ne.symm hd)
    set d := opNorm D with hddef
    have hD' := isHermitian_real_smul d⁻¹ D hD
    have hn : opNorm (((d⁻¹ : ℝ) : ℂ) • D) ≤ 1 := by
      rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hdpos),
        inv_mul_cancel₀ hd]
    have hb := h3 _ hD' hn w
    have heq : D = ((d : ℝ) : ℂ) • (((d⁻¹ : ℝ) : ℂ) • D) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd, Complex.ofReal_one, one_smul]
    rw [heq, pA_smul, Finsupp.smul_apply, frob_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hdpos]
    nlinarith

end Lip

section NC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma tensorOp_apply {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin D => H)) (a : Fin D) :
    (AccessibleMaps.tensorOp B T x) a = ∑ b, B a b • T (x b) := by
  simp [AccessibleMaps.tensorOp, AccessibleMaps.inject, Finset.sum_apply, Pi.single_apply]

omit [CompleteSpace H] in
lemma tensorOp_eq_ampOp {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (T : H →L[ℂ] H) :
    AccessibleMaps.tensorOp B T = ampOp B T := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  rw [tensorOp_apply, ampOp_apply]

/-- Letters of a reduced word, encoded as letters `x_i` / `x_i*`. -/
def encL {Θ : Type*} {s : ℕ} (e1 : Θ ≃ Fin s) (x : Θ × Bool) : Fin s ⊕ Fin s :=
  if x.2 then Sum.inl (e1 x.1) else Sum.inr (e1 x.1)

lemma encL_injective {Θ : Type*} {s : ℕ} (e1 : Θ ≃ Fin s) : Function.Injective (encL e1) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  cases b <;> cases b' <;> simp_all [encL]

/-- A reduced word as a word in the letters `x_i, x_i*`. -/
def enc {Θ : Type*} [DecidableEq Θ] {s : ℕ} (e1 : Θ ≃ Fin s) (w : FreeGroup Θ) : FreeMonoid (Fin s ⊕ Fin s) :=
  FreeMonoid.ofList ((FreeGroup.toWord w).map (encL e1))

lemma enc_injective {Θ : Type*} [DecidableEq Θ] {s : ℕ} (e1 : Θ ≃ Fin s) :
    Function.Injective (enc e1) := by
  intro w w' h
  apply FreeGroup.toWord_injective
  have := congrArg FreeMonoid.toList h
  simp only [enc, FreeMonoid.toList_ofList] at this
  exact (List.map_injective_iff.2 (encL_injective e1)) this

/-- The group polynomial as a `*`-polynomial in the variables `Fin s`. -/
noncomputable def toNC {Θ : Type*} [DecidableEq Θ] {s D : ℕ} (e1 : Θ ≃ Fin s)
    (P : GPoly (Fin D) Θ) : DerandSq.NCPoly D (Fin s) :=
  Finsupp.mapDomain (enc e1) P

lemma dwordOp_enc {Θ : Type*} [DecidableEq Θ] {s : ℕ} (e1 : Θ ≃ Fin s)
    (u : Fin s → H →L[ℂ] H) (w : FreeGroup Θ) :
    DerandSq.wordOp u (enc e1 w) = wordOp (fun θ => u (e1 θ)) w := by
  unfold DerandSq.wordOp wordOp enc
  rw [FreeMonoid.toList_ofList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  rcases x with ⟨θ, b⟩
  cases b <;> simp [encL, DerandSq.letterOp]

lemma toNC_eval {Θ : Type*} [DecidableEq Θ] {s D : ℕ} (e1 : Θ ≃ Fin s) (P : GPoly (Fin D) Θ)
    (u : Fin s → H →L[ℂ] H) :
    DerandSq.NCPoly.eval (toNC e1 P) u = P.eval (fun θ => u (e1 θ)) := by
  have h1 : DerandSq.NCPoly.eval (toNC e1 P) u =
      (toNC e1 P).sum (fun v B => AccessibleMaps.tensorOp B (DerandSq.wordOp u v)) := rfl
  rw [h1, toNC, Finsupp.sum_mapDomain_index]
  · rw [eval_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    rw [tensorOp_eq_ampOp, dwordOp_enc]
  · intro v
    rw [tensorOp_eq_ampOp, ampOp_zero]
  · intro v B B'
    rw [tensorOp_eq_ampOp, tensorOp_eq_ampOp, tensorOp_eq_ampOp, ampOp_add]

end NC

section USide

lemma Q_eq_starProjection (N : ℕ) (hN : 1 ≤ N) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - (N : ℂ)⁻¹ • Matrix.of (fun _ _ : Fin N => (1 : ℂ))) =
      (StrongConv.OnesPerp N).starProjection := by
  rw [Submodule.starProjection_orthogonal]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    Submodule.starProjection_singleton]
  have hw : w = WithLp.toLp 2 w.ofLp := rfl
  rw [hw, Matrix.toEuclideanCLM_toLp]
  have hn : (‖StrongConv.onesVec N‖ ^ 2 : ℝ) = (N : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [StrongConv.onesVec]
  rw [hn]
  ext i
  simp [Matrix.mulVec, dotProduct, StrongConv.onesVec,
    EuclideanSpace.inner_eq_star_dotProduct, div_eq_inv_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]

end USide

section USide2

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `I_D ⊗ T` between `D` copies. -/
noncomputable def liftPi {D : ℕ} (T : E →L[ℂ] F) :
    PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => F) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => F)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun a => T ∘L PiLp.proj 2 (fun _ : Fin D => E) a)

omit [CompleteSpace E] [CompleteSpace F] in
lemma liftPi_apply {D : ℕ} (T : E →L[ℂ] F) (x : PiLp 2 (fun _ : Fin D => E)) (a : Fin D) :
    (liftPi T x) a = T (x a) := by
  simp [liftPi]

omit [CompleteSpace E] in
lemma liftPi_id {D : ℕ} : liftPi (D := D) (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  simp [liftPi_apply]

omit [CompleteSpace E] [CompleteSpace F] in
lemma liftPi_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : ℕ}
    (S : F →L[ℂ] G) (T : E →L[ℂ] F) :
    liftPi (D := D) (S ∘L T) = liftPi S ∘L liftPi T := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  simp [liftPi_apply]

omit [CompleteSpace E] [CompleteSpace F] in
lemma norm_liftPi_le {D : ℕ} (T : E →L[ℂ] F) : ‖liftPi (D := D) T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin D => F) (liftPi T x)
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin D => E) x
  have h3 : ‖liftPi T x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
    rw [h1, mul_pow, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [liftPi_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h3

omit [CompleteSpace E] [CompleteSpace F] in
lemma ampOp_comp_liftPi {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (Tf : F →L[ℂ] F) (Tp : E →L[ℂ] E)
    (ι : E →L[ℂ] F) (h : Tf ∘L ι = ι ∘L Tp) :
    ampOp B Tf ∘L liftPi ι = liftPi ι ∘L ampOp B Tp := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  simp only [ContinuousLinearMap.comp_apply, ampOp_apply, liftPi_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact congrArg (fun L => L (x b)) h

omit [CompleteSpace E] [CompleteSpace F] in
lemma list_prod_comp {α : Type*} (l : List α) (f : α → F →L[ℂ] F) (g : α → E →L[ℂ] E)
    (ι : E →L[ℂ] F) (h : ∀ a, f a ∘L ι = ι ∘L g a) :
    (l.map f).prod ∘L ι = ι ∘L (l.map g).prod := by
  induction l with
  | nil => simp; rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    change (f a * (l.map f).prod) ∘L ι = ι ∘L (g a * (l.map g).prod)
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
      ih, ← ContinuousLinearMap.comp_assoc, h a, ContinuousLinearMap.comp_assoc]

lemma wordOp_comp {Θ : Type*} [DecidableEq Θ] (Wf : Θ → F →L[ℂ] F) (Wp : Θ → E →L[ℂ] E)
    (ι : E →L[ℂ] F) (h1 : ∀ θ, Wf θ ∘L ι = ι ∘L Wp θ)
    (h2 : ∀ θ, star (Wf θ) ∘L ι = ι ∘L star (Wp θ)) (w : FreeGroup Θ) :
    wordOp Wf w ∘L ι = ι ∘L wordOp Wp w := by
  unfold wordOp
  apply list_prod_comp
  rintro ⟨θ, b⟩
  cases b
  · simpa using h2 θ
  · simpa using h1 θ

lemma eval_comp_liftPi {Θ : Type*} [DecidableEq Θ] {D : ℕ} (P : GPoly (Fin D) Θ)
    (Wf : Θ → F →L[ℂ] F) (Wp : Θ → E →L[ℂ] E)
    (ι : E →L[ℂ] F) (h1 : ∀ θ, Wf θ ∘L ι = ι ∘L Wp θ)
    (h2 : ∀ θ, star (Wf θ) ∘L ι = ι ∘L star (Wp θ)) :
    P.eval Wf ∘L liftPi ι = liftPi ι ∘L P.eval Wp := by
  unfold GPoly.eval
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (fun L => L x) (ampOp_comp_liftPi _ _ _ ι (wordOp_comp Wf Wp ι h1 h2 w))

end USide2

section USide3

lemma star_permOp' {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    star (DerandSq.permOp σ) = DerandSq.permOp σ⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h : DerandSq.permOp σ⁻¹ x = (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ).symm x := by
    simp [DerandSq.permOp, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.Perm.inv_def]
  rw [h]
  have := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ).inner_map_map
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ).symm x) y
  rw [LinearIsometryEquiv.apply_symm_apply] at this
  rw [← this]
  rfl

lemma permOp_comp_subtype {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    DerandSq.permOp σ ∘L (StrongConv.OnesPerp N).subtypeL =
      (StrongConv.OnesPerp N).subtypeL ∘L StrongConv.permOpPerp σ :=
  ContinuousLinearMap.ext fun _ => rfl

lemma star_permOpPerp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    star (StrongConv.permOpPerp σ) = StrongConv.permOpPerp σ⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner]
  have e1 : ((StrongConv.permOpPerp σ⁻¹ x : StrongConv.OnesPerp N) : EuclideanSpace ℂ (Fin N)) =
      DerandSq.permOp σ⁻¹ x := rfl
  have e2 : ((StrongConv.permOpPerp σ y : StrongConv.OnesPerp N) : EuclideanSpace ℂ (Fin N)) =
      DerandSq.permOp σ y := rfl
  rw [e1, e2, ← star_permOp', ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

lemma starPermOp_comp_subtype {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    star (DerandSq.permOp σ) ∘L (StrongConv.OnesPerp N).subtypeL =
      (StrongConv.OnesPerp N).subtypeL ∘L star (StrongConv.permOpPerp σ) := by
  rw [star_permOp', star_permOpPerp]
  exact permOp_comp_subtype σ⁻¹

lemma tensorOp_one_eq_liftPi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : ℕ} (Q : E →L[ℂ] E) :
    AccessibleMaps.tensorOp (1 : Matrix (Fin D) (Fin D) ℂ) Q = liftPi Q := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  rw [tensorOp_apply, liftPi_apply]
  simp [Matrix.one_apply]

lemma norm_perpCompress_eval {Θ : Type*} [DecidableEq Θ] {D N : ℕ} (hN : 1 ≤ N)
    (P : GPoly (Fin D) Θ) (σ : Θ → Equiv.Perm (Fin N)) :
    ‖DerandSq.perpCompress D N (P.eval (fun θ => DerandSq.permOp (σ θ)))‖ =
      ‖P.eval (Utuple σ)‖ := by
  set ι := (StrongConv.OnesPerp N).subtypeL with hι
  set π := (StrongConv.OnesPerp N).orthogonalProjectionOnto with hπ
  set Yp := P.eval (Utuple σ) with hYp
  have hπι : π ∘L ι = ContinuousLinearMap.id ℂ _ :=
    ContinuousLinearMap.ext fun v => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hQ : AccessibleMaps.tensorOp (1 : Matrix (Fin D) (Fin D) ℂ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - (N : ℂ)⁻¹ • Matrix.of (fun _ _ : Fin N => (1 : ℂ)))) =
      liftPi ι ∘L liftPi π := by
    rw [tensorOp_one_eq_liftPi, Q_eq_starProjection N hN, Submodule.starProjection, liftPi_comp]
  have hint : P.eval (fun θ => DerandSq.permOp (σ θ)) ∘L liftPi ι = liftPi ι ∘L Yp :=
    eval_comp_liftPi P _ _ ι (fun θ => permOp_comp_subtype (σ θ))
      (fun θ => starPermOp_comp_subtype (σ θ))
  have hpc : DerandSq.perpCompress D N (P.eval (fun θ => DerandSq.permOp (σ θ))) =
      liftPi ι ∘L (Yp ∘L liftPi π) := by
    unfold DerandSq.perpCompress
    simp only []
    rw [hQ]
    calc (liftPi ι ∘L liftPi π) ∘L (P.eval (fun θ => DerandSq.permOp (σ θ)) ∘L
          (liftPi ι ∘L liftPi π))
        = liftPi ι ∘L (liftPi π ∘L ((P.eval (fun θ => DerandSq.permOp (σ θ)) ∘L liftPi ι) ∘L
          liftPi π)) := by simp only [ContinuousLinearMap.comp_assoc]
      _ = liftPi ι ∘L (liftPi π ∘L ((liftPi ι ∘L Yp) ∘L liftPi π)) := by rw [hint]
      _ = liftPi ι ∘L ((liftPi π ∘L liftPi ι) ∘L (Yp ∘L liftPi π)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = liftPi ι ∘L (Yp ∘L liftPi π) := by
          rw [← liftPi_comp, hπι, liftPi_id, ContinuousLinearMap.id_comp]
  have hιn : ‖liftPi (D := D) ι‖ ≤ 1 := (norm_liftPi_le ι).trans (Submodule.norm_subtypeL_le _)
  have hπn : ‖liftPi (D := D) π‖ ≤ 1 :=
    (norm_liftPi_le π).trans (Submodule.orthogonalProjectionOnto_norm_le _)
  rw [hpc]
  apply le_antisymm
  · calc ‖liftPi ι ∘L (Yp ∘L liftPi π)‖ ≤ ‖liftPi (D := D) ι‖ * (‖Yp‖ * ‖liftPi (D := D) π‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖Yp‖ * 1) := by
          apply mul_le_mul hιn (mul_le_mul_of_nonneg_left hπn (norm_nonneg _)) (by positivity)
            zero_le_one
      _ = ‖Yp‖ := by ring
  · have hY : Yp = liftPi π ∘L ((liftPi ι ∘L (Yp ∘L liftPi π)) ∘L liftPi ι) := by
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← liftPi_comp π ι, hπι, liftPi_id, ContinuousLinearMap.comp_id,
        ← ContinuousLinearMap.comp_assoc, ← liftPi_comp π ι, hπι, liftPi_id,
        ContinuousLinearMap.id_comp]
    calc ‖Yp‖ = ‖liftPi π ∘L ((liftPi ι ∘L (Yp ∘L liftPi π)) ∘L liftPi ι)‖ := by
          rw [← hY]
      _ ≤ ‖liftPi (D := D) π‖ * (‖liftPi ι ∘L (Yp ∘L liftPi π)‖ * ‖liftPi (D := D) ι‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖liftPi ι ∘L (Yp ∘L liftPi π)‖ * 1) := by
          apply mul_le_mul hπn (mul_le_mul_of_nonneg_left hιn (norm_nonneg _)) (by positivity)
            zero_le_one
      _ = _ := by ring

end USide3

section LSide

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma norm_conj_le (e : H ≃ₗᵢ[ℂ] K) (x : H →L[ℂ] H) : ‖e.conjStarAlgEquiv x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map]
  calc ‖x (e.symm y)‖ ≤ ‖x‖ * ‖e.symm y‖ := x.le_opNorm _
    _ = ‖x‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]

lemma norm_conj_eq (e : H ≃ₗᵢ[ℂ] K) (x : H →L[ℂ] H) : ‖e.conjStarAlgEquiv x‖ = ‖x‖ := by
  apply le_antisymm (norm_conj_le e x)
  have h : e.symm.conjStarAlgEquiv (e.conjStarAlgEquiv x) = x := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp
  calc ‖x‖ = ‖e.symm.conjStarAlgEquiv (e.conjStarAlgEquiv x)‖ := by rw [h]
    _ ≤ ‖e.conjStarAlgEquiv x‖ := norm_conj_le _ _

lemma wordOp_map {Θ : Type*} [DecidableEq Θ] (f : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (W : Θ → H →L[ℂ] H) (w : FreeGroup Θ) :
    wordOp (fun θ => f (W θ)) w = f (wordOp W w) := by
  unfold wordOp
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨θ, b⟩ _
  cases b
  · simp only [Function.comp, Bool.false_eq_true, ↓reduceIte]
    exact (f.map_star' (W θ)).symm
  · rfl

lemma ampOp_conj {D : ℕ} (e : H ≃ₗᵢ[ℂ] K) (B : Matrix (Fin D) (Fin D) ℂ) (T : H →L[ℂ] H) :
    ampOp B (e.conjStarAlgEquiv T) =
      (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin D => e)).conjStarAlgEquiv
        (ampOp B T) := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext a
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ampOp_apply,
    LinearIsometryEquiv.piLpCongrRight_apply]
  simp only [ampOp_apply, map_sum, map_smul, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2

lemma eval_conj {Θ : Type*} [DecidableEq Θ] {D : ℕ} (e : H ≃ₗᵢ[ℂ] K) (P : GPoly (Fin D) Θ)
    (W : Θ → H →L[ℂ] H) :
    P.eval (fun θ => e.conjStarAlgEquiv (W θ)) =
      (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin D => e)).conjStarAlgEquiv
        (P.eval W) := by
  unfold GPoly.eval
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [wordOp_map, ampOp_conj]

end LSide

section LpMap

/-- Reindexing `ℓ²(α) → ℓ²(β)` along a bijection. -/
noncomputable def lpMapL {α β : Type*} (e : α ≃ β) : DerandSq.L2 α →ₗ[ℂ] DerandSq.L2 β where
  toFun f := ⟨fun b => f (e.symm b), by
    have hf := lp.memℓp f
    rw [memℓp_gen_iff (by norm_num)] at hf
    show Memℓp (fun b : β => f (e.symm b)) 2
    rw [memℓp_gen_iff (by norm_num)]
    exact (e.symm.summable_iff (f := fun a : α => ‖f a‖ ^ (2 : ENNReal).toReal)).mpr hf⟩
  map_add' f f' := by ext b; rfl
  map_smul' c f := by ext b; rfl

lemma lpMapL_apply {α β : Type*} (e : α ≃ β) (f : DerandSq.L2 α) (b : β) :
    lpMapL e f b = f (e.symm b) := rfl

lemma norm_lpMapL {α β : Type*} (e : α ≃ β) (f : DerandSq.L2 α) : ‖lpMapL e f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  simp only [lpMapL_apply]
  exact e.symm.tsum_eq (fun a => ‖f a‖ ^ (2 : ENNReal).toReal)

/-- `ℓ²(α) ≃ ℓ²(β)` along a bijection. -/
noncomputable def lpEquiv {α β : Type*} (e : α ≃ β) : DerandSq.L2 α ≃ₗᵢ[ℂ] DerandSq.L2 β :=
  { toLinearEquiv :=
      { toLinearMap := lpMapL e
        invFun := lpMapL e.symm
        left_inv := fun f => by ext a; simp [lpMapL_apply]
        right_inv := fun f => by ext b; simp [lpMapL_apply] }
    norm_map' := norm_lpMapL e }

lemma lpEquiv_apply {α β : Type*} (e : α ≃ β) (f : DerandSq.L2 α) (b : β) :
    lpEquiv e f b = f (e.symm b) := rfl

lemma lpEquiv_symm_apply {α β : Type*} (e : α ≃ β) (f : DerandSq.L2 β) (a : α) :
    (lpEquiv e).symm f a = f (e a) := by
  show lpMapL e.symm f a = f (e a)
  rw [lpMapL_apply]
  simp

lemma leftReg_apply' {G : Type*} [Group G] (g : G) (f : DerandSq.L2 G) (h : G) :
    DerandSq.leftReg g f h = f (g⁻¹ * h) := rfl

lemma conj_leftReg {G G' : Type*} [Group G] [Group G'] (φ : G ≃* G') (g : G) :
    (lpEquiv φ.toEquiv).conjStarAlgEquiv (DerandSq.leftReg g) = DerandSq.leftReg (φ g) := by
  refine ContinuousLinearMap.ext fun f => ?_
  ext b
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, lpEquiv_apply, leftReg_apply',
    leftReg_apply', lpEquiv_symm_apply]
  congr 1
  simp [map_mul, map_inv]

end LpMap

section PC

lemma norm_eval_Lside {Θ : Type*} [DecidableEq Θ] {s D : ℕ} (e1 : Θ ≃ Fin s)
    (P : GPoly (Fin D) Θ) :
    ‖P.eval (fun θ => DerandSq.leftReg (FreeGroup.of (e1 θ)))‖ = ‖P.eval (Ltuple Θ)‖ := by
  set φ := FreeGroup.freeGroupCongr e1 with hφ
  have h : (fun θ => DerandSq.leftReg (FreeGroup.of (e1 θ))) =
      fun θ => (lpEquiv φ.toEquiv).conjStarAlgEquiv (Ltuple Θ θ) := by
    funext θ
    rw [Ltuple, conj_leftReg]
    congr 1
  rw [h, eval_conj, norm_conj_eq]

lemma norm_leftReg_le {G : Type*} [Group G] (g : G) : ‖DerandSq.leftReg g‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma norm_permOpPerp_le {N : ℕ} (σ : Equiv.Perm (Fin N)) : ‖StrongConv.permOpPerp σ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have : ‖StrongConv.permOpPerp σ x‖ = ‖DerandSq.permOp σ (x : EuclideanSpace ℂ (Fin N))‖ := rfl
  rw [this]
  simp [DerandSq.permOp]

lemma coinProb_eq_uniformProb {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (E : Y → Prop) :
    PunctSketch.coinProb (fun x => E (e x)) = StrongConv.uniformProb E := by
  classical
  unfold PunctSketch.coinProb StrongConv.uniformProb
  congr 1
  · congr 1
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun x => Iff.rfl))
  · congr 1
    exact Fintype.card_congr e

end PC

section PCmain

variable {k m ℓ : ℕ}

lemma shift_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Θ : Type*} [DecidableEq Θ] {D : ℕ} [Nontrivial (PiLp 2 (fun _ : Fin D => E))]
    (P : GPoly (Fin D) Θ) (hP : P.IsSelfAdjoint) (W : Θ → E →L[ℂ] E)
    (c : ℝ) (hc : ‖P.eval W‖ ≤ c) :
    ‖GPoly.eval (P + Finsupp.single (1 : FreeGroup Θ) ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))) W‖ =
      maxSpec (P.eval W) + c := by
  rw [eval_add, eval_single_one]
  have h : (c : ℂ) • (1 : PiLp 2 (fun _ : Fin D => E) →L[ℂ] PiLp 2 (fun _ : Fin D => E)) =
      algebraMap ℝ _ c := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [h]
  exact norm_add_const_eq _ (isSelfAdjoint_eval P hP W) c hc

lemma maxSpec_reidx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι κ Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq Θ]
    (e : ι ≃ κ) (p : GPoly ι Θ) (W : Θ → E →L[ℂ] E) :
    maxSpec ((reidx e p).eval W) = maxSpec (p.eval W) := by
  unfold maxSpec
  rw [spectrum_reidx]

lemma pointwise_conv (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hqm : q ≤ m) (hℓ : 1 ≤ ℓ)
    (R0 : ℝ) (h3 : ∀ A : Matrix (Fin k) (Fin k) ℂ, A.IsHermitian → opNorm A ≤ 1 →
      ∀ w, frob (pA q R A w) ≤ R0)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (hAn : opNorm A ≤ 1)
    (ε' : ℝ) (hε' : 0 < ε') :
    Tendsto (fun N : ℕ => StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) =>
      ε' ≤ |maxSpec ((pA q R A).eval (Utuple σ)) -
        maxSpec ((pA q R A).eval (Ltuple (Theta k m)))|)) atTop (𝓝 0) := by
  classical
  set s := Fintype.card (Theta k m) with hs
  let e1 : Theta k m ≃ Fin s := Fintype.equivFin _
  set r0 := k ^ 2 * q * m * ℓ with hr0
  have hr0pos : 1 ≤ r0 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow 2 k (by omega)) hq)
      hm) hℓ
    simpa using this
  let e2 : Gidx k m q ℓ ≃ Fin r0 := Fintype.equivFinOfCardEq (card_Gidx k m q ℓ hqm)
  set p' := reidx e2 (pA q R A) with hp'
  have hp'sa : p'.IsSelfAdjoint := isSelfAdjoint_reidx e2 _ (pA_selfAdjoint q R A hA)
  set c : ℝ := ((s ^ 2 : ℕ) : ℝ) * ((Fintype.card (Fin r0) : ℝ) ^ 2 * R0) with hc
  have hbound : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (W : Theta k m → E →L[ℂ] E), (∀ θ, ‖W θ‖ ≤ 1) → ‖p'.eval W‖ ≤ c := by
    intro E _ _ _ W hW
    exact norm_eval_le_frob p' W hW R0
      (fun w => by rw [hp', reidx_apply, frob_reindex]; exact h3 A hA hAn w) (s ^ 2)
      (by rw [hp', reidx_support]; exact pA_support_card q R A)
  set qq := p' + Finsupp.single (1 : FreeGroup (Theta k m))
    ((c : ℂ) • (1 : Matrix (Fin r0) (Fin r0) ℂ)) with hqq
  have hBC := (DerandSq.theorem_2_14 r0 s 0 ε' hε').1 (toNC e1 qq)
  haveI : Nonempty (Fin r0) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (L2G (FreeGroup (Theta k m))) := l2_nontrivial _
  haveI : Nontrivial (PiLp 2 (fun _ : Fin r0 => L2G (FreeGroup (Theta k m)))) := piLp_nontrivial
  have hL : ‖DerandSq.NCPoly.eval (toNC e1 qq) (fun i => DerandSq.leftReg (FreeGroup.of i))‖ =
      maxSpec ((pA q R A).eval (Ltuple (Theta k m))) + c := by
    rw [toNC_eval, norm_eval_Lside e1 qq, hqq,
      shift_norm_eq p' hp'sa (Ltuple _) c (hbound _ _ (fun θ => norm_leftReg_le _)), hp',
      maxSpec_reidx]
  have hU : ∀ N, 2 ≤ N → ∀ U : Fin s → Equiv.Perm (Fin N),
      ‖DerandSq.perpCompress r0 N
          (DerandSq.NCPoly.eval (toNC e1 qq) (fun i => DerandSq.permOp (U i)))‖ =
        maxSpec ((pA q R A).eval (Utuple (fun θ => U (e1 θ)))) + c := by
    intro N hN U
    haveI := onesPerp_nontrivial N hN
    haveI : Nontrivial (PiLp 2 (fun _ : Fin r0 => StrongConv.OnesPerp N)) := piLp_nontrivial
    rw [toNC_eval, norm_perpCompress_eval (by omega) qq (fun θ => U (e1 θ)), hqq,
      shift_norm_eq p' hp'sa (Utuple _) c (hbound _ _ (fun θ => norm_permOpPerp_le _)), hp',
      maxSpec_reidx]
  refine hBC.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  let eU : (Fin s → Equiv.Perm (Fin N)) ≃ (Theta k m → Equiv.Perm (Fin N)) :=
    { toFun := fun U θ => U (e1 θ)
      invFun := fun σ i => σ (e1.symm i)
      left_inv := fun U => by funext i; simp
      right_inv := fun σ => by funext θ; simp }
  rw [← coinProb_eq_uniformProb eU]
  congr 1
  funext U
  rw [hU N hN U, hL, add_sub_add_right_eq_sub]
  rfl

end PCmain

section Prob

lemma uniformProb_nonneg {X : Type*} [Fintype X] (E : X → Prop) :
    0 ≤ StrongConv.uniformProb E := by
  classical
  unfold StrongConv.uniformProb
  positivity

lemma uniformProb_mono {X : Type*} [Fintype X] {E F : X → Prop} (h : ∀ x, E x → F x) :
    StrongConv.uniformProb E ≤ StrongConv.uniformProb F := by
  classical
  unfold StrongConv.uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun a _ => h a))

lemma uniformProb_le_one {X : Type*} [Fintype X] (E : X → Prop) :
    StrongConv.uniformProb E ≤ 1 := by
  classical
  unfold StrongConv.uniformProb
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

lemma uniformProb_add_ge {X : Type*} [Fintype X] [Nonempty X] (E F : X → Prop)
    (h : ∀ x, E x ∨ F x) : 1 ≤ StrongConv.uniformProb E + StrongConv.uniformProb F := by
  classical
  unfold StrongConv.uniformProb
  have hpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [← add_div, le_div_iff₀ hpos, one_mul]
  have hsub : (Finset.univ : Finset X) ⊆ Finset.univ.filter E ∪ Finset.univ.filter F := by
    intro x _
    rcases h x with hx | hx
    · exact Finset.mem_union_left _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx)
    · exact Finset.mem_union_right _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ] at this
  exact_mod_cast this

lemma uniformProb_exists_le {ι X : Type*} [Fintype X] (t : Finset ι) (B : ι → X → Prop) :
    StrongConv.uniformProb (fun x => ∃ i ∈ t, B i x) ≤ ∑ i ∈ t, StrongConv.uniformProb (B i) := by
  classical
  unfold StrongConv.uniformProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun x => ∃ i ∈ t, B i x) ⊆
      t.biUnion (fun i => Finset.univ.filter (B i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h3 : ((Finset.univ.filter (fun x => ∃ i ∈ t, B i x)).card : ℝ) ≤
      ∑ i ∈ t, ((Finset.univ.filter (B i)).card : ℝ) := by exact_mod_cast h2
  convert h3
  rfl

end Prob

section Net

set_option synthInstance.maxHeartbeats 400000 in
lemma toE_star {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (star A) = star (Matrix.toEuclideanCLM (𝕜 := ℂ) A) :=
  map_star _ A

set_option synthInstance.maxHeartbeats 400000 in
lemma toE_symm_star {k : ℕ} (T : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k)).symm (star T) =
      star ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k)).symm T) :=
  map_star _ T

lemma toE_selfAdjoint {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A) := by
  unfold IsSelfAdjoint
  rw [← toE_star, Matrix.star_eq_conjTranspose, hA.eq]

lemma exists_net (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ t : Finset (Matrix (Fin k) (Fin k) ℂ), (∀ B ∈ t, B ∈ unitBallSA k) ∧
      ∀ A ∈ unitBallSA k, ∃ B ∈ t, opNorm (A - B) < η := by
  classical
  set toE := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k) with htoE
  set S : Set (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :=
    {T | IsSelfAdjoint T} ∩ Metric.closedBall 0 1 with hS
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · have : {T : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) | IsSelfAdjoint T} =
            {T | ContinuousLinearMap.adjoint T = T} := by
          ext T; simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
        rw [this]
        exact isClosed_eq (ContinuousLinearMap.adjoint (𝕜 := ℂ)
          (E := EuclideanSpace ℂ (Fin k)) (F := EuclideanSpace ℂ (Fin k))).continuous
          continuous_id
      · exact Metric.isClosed_closedBall
    · exact Metric.isBounded_closedBall.subset Set.inter_subset_right
  obtain ⟨t, htS, htf, hcov⟩ := finite_cover_balls_of_compact hSc hη
  refine ⟨htf.toFinset.image toE.symm, ?_, ?_⟩
  · intro B hB
    rw [Finset.mem_image] at hB
    obtain ⟨T, hT, rfl⟩ := hB
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hTsa, hTn⟩ := htS hT
    refine ⟨?_, ?_⟩
    · unfold Matrix.IsHermitian
      rw [← Matrix.star_eq_conjTranspose, htoE, ← toE_symm_star]
      congr 1
    · unfold opNorm
      rw [← htoE, StarAlgEquiv.apply_symm_apply]
      simpa using hTn
  · intro A hA
    have hAS : toE A ∈ S := ⟨toE_selfAdjoint A hA.1, by simpa [opNorm] using hA.2⟩
    have := hcov hAS
    rw [Set.mem_iUnion₂] at this
    obtain ⟨T, hT, hball⟩ := this
    refine ⟨toE.symm T, Finset.mem_image.2 ⟨T, by simpa using hT, rfl⟩, ?_⟩
    unfold opNorm
    rw [← htoE, map_sub, StarAlgEquiv.apply_symm_apply, ← dist_eq_norm]
    exact hball

end Net

section Lip2

variable {k m ℓ : ℕ}

lemma lip_bound (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (R0 : ℝ) (hR0 : 0 ≤ R0)
    (h3 : ∀ A : Matrix (Fin k) (Fin k) ℂ, A.IsHermitian → opNorm A ≤ 1 →
      ∀ w, frob (pA q R A w) ≤ R0)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial (PiLp 2 (fun _ : Gidx k m q ℓ => E))]
    (W : Theta k m → E →L[ℂ] E) (hW : ∀ θ, ‖W θ‖ ≤ 1)
    (A B : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |maxSpec ((pA q R A).eval W) - maxSpec ((pA q R B).eval W)| ≤
      ((Fintype.card (Theta k m) ^ 2 : ℕ) : ℝ) * ((Fintype.card (Gidx k m q ℓ) : ℝ) ^ 2 * R0) *
        opNorm (A - B) := by
  refine (abs_maxSpec_sub_le _ _ (isSelfAdjoint_eval _ (pA_selfAdjoint q R A hA) W)
    (isSelfAdjoint_eval _ (pA_selfAdjoint q R B hB) W)).trans ?_
  rw [← eval_sub, ← pA_sub]
  have := norm_eval_le_frob (pA q R (A - B)) W hW (R0 * opNorm (A - B))
    (fun w => frob_pA_le q R R0 hR0 h3 (A - B) (hA.sub hB) w) (Fintype.card (Theta k m) ^ 2)
    (pA_support_card q R (A - B))
  calc _ ≤ _ := this
    _ = _ := by ring

end Lip2

end W3T45

/-- Theorem 4.5 (Random permutations), arXiv:2608.25961v2, p. 24. -/
theorem solution (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) => ε < supErrN q R σ))
      atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) => errN q R σ ≤ ε))
      atTop (𝓝 1)) := by
  obtain ⟨h1, h2, h3⟩ := lemma_4_2 k m q ℓ hk hm hq hqm R hR
  have hℓ : 1 ≤ ℓ := W3T45.ell_pos (by omega) (by omega) R hR
  set R0 : ℝ := ((k ^ 2 * m ^ 2 : ℕ) : ℝ) * Real.sqrt ℓ with hR0def
  have hR0 : 0 ≤ R0 := by positivity
  set Lc : ℝ := ((Fintype.card (Theta k m) ^ 2 : ℕ) : ℝ) *
    ((Fintype.card (Gidx k m q ℓ) : ℝ) ^ 2 * R0) with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  set L : ℝ := Lc + 1 with hL
  have hLpos : 0 < L := by positivity
  haveI : Nonempty (Gidx k m q ℓ) :=
    ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), by
      show (0 : ℕ) < q
      omega⟩⟩
  haveI := W3T45.l2_nontrivial (FreeGroup (Theta k m))
  haveI : Nontrivial (PiLp 2 (fun _ : Gidx k m q ℓ => L2G (FreeGroup (Theta k m)))) :=
    W3T45.piLp_nontrivial
  have key : ∀ ε : ℝ, 0 < ε → ∃ t : Finset (Matrix (Fin k) (Fin k) ℂ),
      Tendsto (fun N : ℕ => StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) =>
        ∃ B ∈ t, ε / 3 ≤ |maxSpec ((pA q R B).eval (Utuple σ)) -
          maxSpec ((pA q R B).eval (Ltuple (Theta k m)))|)) atTop (𝓝 0) ∧
      ∀ N, 2 ≤ N → ∀ σ : Theta k m → Equiv.Perm (Fin N),
        (¬ ∃ B ∈ t, ε / 3 ≤ |maxSpec ((pA q R B).eval (Utuple σ)) -
          maxSpec ((pA q R B).eval (Ltuple (Theta k m)))|) →
        ∀ A ∈ unitBallSA k,
          |lamMaxN q R σ (GammaN q R σ A) - supportFn (Kbody k ((q : ℝ) / m)) A| ≤ ε := by
    intro ε hε
    obtain ⟨t, ht, hcov⟩ := W3T45.exists_net k (ε / (3 * L)) (by positivity)
    refine ⟨t, ?_, ?_⟩
    · have hsum := tendsto_finset_sum t (fun B hB => W3T45.pointwise_conv q R (by omega)
        (by omega) hq hqm.le hℓ R0 h3 B (ht B hB).1 (ht B hB).2 (ε / 3) (by positivity))
      rw [Finset.sum_const_zero] at hsum
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun N => W3T45.uniformProb_nonneg _) (fun N => W3T45.uniformProb_exists_le t _)
    · intro N hN σ hgood A hA
      push Not at hgood
      obtain ⟨B, hBt, hAB⟩ := hcov A hA
      have hBb := ht B hBt
      rw [h1 N hN σ A hA.1, h2 A hA.1]
      haveI := W3T45.onesPerp_nontrivial N hN
      haveI : Nontrivial (PiLp 2 (fun _ : Gidx k m q ℓ => StrongConv.OnesPerp N)) :=
        W3T45.piLp_nontrivial
      have lU := W3T45.lip_bound q R R0 hR0 h3 (Utuple σ)
        (fun θ => W3T45.norm_permOpPerp_le _) A B hA.1 hBb.1
      have lL := W3T45.lip_bound q R R0 hR0 h3 (Ltuple (Theta k m))
        (fun θ => W3T45.norm_leftReg_le _) A B hA.1 hBb.1
      have hB := hgood B hBt
      have hd0 : 0 ≤ opNorm (A - B) := W3T45.opNorm_nonneg _
      have hd : Lc * opNorm (A - B) ≤ ε / 3 := by
        have e1 : Lc * opNorm (A - B) ≤ L * opNorm (A - B) :=
          mul_le_mul_of_nonneg_right (by linarith) hd0
        have e2 : L * opNorm (A - B) ≤ L * (ε / (3 * L)) :=
          mul_le_mul_of_nonneg_left hAB.le hLpos.le
        have e3 : L * (ε / (3 * L)) = ε / 3 := by field_simp
        linarith
      rw [← hLc] at lU lL
      have a1 := abs_le.1 lU
      have a2 := abs_le.1 lL
      have a3 := abs_lt.1 hB
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hne : (unitBallSA k).Nonempty := ⟨0, by simp [unitBallSA, opNorm]⟩
  constructor
  · intro ε hε
    obtain ⟨t, ht1, ht2⟩ := key ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1
      (Eventually.of_forall fun N => W3T45.uniformProb_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    apply W3T45.uniformProb_mono
    intro σ hσ
    by_contra hcon
    have hall := ht2 N hN σ hcon
    have hsup : supErrN q R σ ≤ ε := by
      apply csSup_le (hne.image _)
      rintro _ ⟨A, hA, rfl⟩
      exact hall A hA
    linarith
  · intro ε hε
    obtain ⟨t, ht1, ht2⟩ := key ε hε
    have hlow : ∀ᶠ N in atTop,
        1 - StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) =>
          ∃ B ∈ t, ε / 3 ≤ |maxSpec ((pA q R B).eval (Utuple σ)) -
            maxSpec ((pA q R B).eval (Ltuple (Theta k m)))|) ≤
        StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) => errN q R σ ≤ ε) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have := W3T45.uniformProb_add_ge (fun σ : Theta k m → Equiv.Perm (Fin N) => errN q R σ ≤ ε)
        (fun σ => ∃ B ∈ t, ε / 3 ≤ |maxSpec ((pA q R B).eval (Utuple σ)) -
          maxSpec ((pA q R B).eval (Ltuple (Theta k m)))|) (fun σ => by
            by_cases hb : ∃ B ∈ t, ε / 3 ≤ |maxSpec ((pA q R B).eval (Utuple σ)) -
                maxSpec ((pA q R B).eval (Ltuple (Theta k m)))|
            · exact Or.inr hb
            · left
              have hall := ht2 N hN σ hb
              apply csSup_le (hne.image _)
              rintro _ ⟨A, hA, rfl⟩
              exact (le_abs_self _).trans (hall A hA))
      linarith
    have hlim : Tendsto (fun N : ℕ => 1 - StrongConv.uniformProb
        (fun σ : Theta k m → Equiv.Perm (Fin N) =>
          ∃ B ∈ t, ε / 3 ≤ |maxSpec ((pA q R B).eval (Utuple σ)) -
            maxSpec ((pA q R B).eval (Ltuple (Theta k m)))|)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub ht1
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow
      (Eventually.of_forall fun N => W3T45.uniformProb_le_one _)
