-- Prove2me | solution 1 for HamSimOptLB.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:53:06.400777+00:00
-- url     : https://prove2.me/submissions/a5eb5eba-e110-43a8-b4ec-4bee58342f18

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
import Definitions.hex_42.hex_14.Def_HamSimOptLB_TimeEvolution
import Definitions.hex_22.hex_4b.Def_HamSimOptLB_GateInstances
import Theorems.hex_ff.hex_36.Thm_HamSimOptLB_lemma_4
import Theorems.hex_b0.hex_af.Thm_HamSimOptLB_lemma_6
import Theorems.hex_dc.hex_a5.Thm_HamSimOptLB_lemma_7

open HamSimOptLB
open SparseHamSim
open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L4

section Eig

theorem sum_eig_of_eq {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n n ℂ) (M' : Matrix m m ℂ) (hM : M.IsHermitian) (hM' : M'.IsHermitian) (e : n ≃ m)
    (h : M' = Matrix.reindex e e M) (f : ℝ → ℝ) :
    ∑ i, f (hM'.eigenvalues i) = ∑ i, f (hM.eigenvalues i) := by
  have h1 := hM'.roots_charpoly_eq_eigenvalues
  have h2 := hM.roots_charpoly_eq_eigenvalues
  have hc : M'.charpoly = M.charpoly := by rw [h, Matrix.charpoly_reindex]
  rw [hc, h2] at h1
  have h4 : Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map hM'.eigenvalues Finset.univ.val := by
    have h3 := congrArg (Multiset.map (RCLike.re : ℂ → ℝ)) h1
    simpa [Multiset.map_map, Function.comp_def] using h3
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h5 : Multiset.map (fun i => f (hM'.eigenvalues i)) Finset.univ.val =
      Multiset.map f (Multiset.map hM'.eigenvalues Finset.univ.val) := by rw [Multiset.map_map]; rfl
  have h6 : Multiset.map (fun i => f (hM.eigenvalues i)) Finset.univ.val =
      Multiset.map f (Multiset.map hM.eigenvalues Finset.univ.val) := by rw [Multiset.map_map]; rfl
  rw [h5, h6, h4]

theorem traceNorm_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A : Matrix n n ℂ) : traceNorm (Matrix.reindex e e A) = traceNorm A := by
  unfold traceNorm
  have hEq : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ * A) := by
    rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
  exact sum_eig_of_eq _ _ _ _ e hEq (fun x => Real.sqrt x)

theorem traceDist_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A B : Matrix n n ℂ) :
    traceDist (Matrix.reindex e e A) (Matrix.reindex e e B) = traceDist A B := by
  unfold traceDist
  have : Matrix.reindex e e A - Matrix.reindex e e B = Matrix.reindex e e (A - B) := by ext i j; rfl
  rw [this, traceNorm_reindex]

theorem trace_reindex' {n m : Type} [Fintype n] [Fintype m] (e : n ≃ m) (A : Matrix n n ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun i => rfl)

end Eig

section Relab
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- The basis relabelling `x ↦ x ∘ σ`. -/
def bE (σ : X' ≃ X) : (X → Fin 2) ≃ (X' → Fin 2) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))

theorem bE_apply (σ : X' ≃ X) (x : X → Fin 2) (q : X') : bE σ x q = x (σ q) := rfl

theorem bE_symm_apply (σ : X' ≃ X) (x : X' → Fin 2) (q : X) : (bE σ).symm x q = x (σ.symm q) := rfl

/-- Relabel an operator along `σ : X' ≃ X`. -/
def relab (σ : X' ≃ X) (M : Op X) : Op X' := Matrix.reindex (bE σ) (bE σ) M

theorem relab_apply (σ : X' ≃ X) (M : Op X) (x y : X' → Fin 2) :
    relab σ M x y = M ((bE σ).symm x) ((bE σ).symm y) := rfl

theorem relab_mul (σ : X' ≃ X) (A B : Op X) : relab σ (A * B) = relab σ A * relab σ B := by
  unfold relab
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem relab_one (σ : X' ≃ X) : relab σ (1 : Op X) = 1 := by
  unfold relab; simp

theorem relab_conjTranspose (σ : X' ≃ X) (A : Op X) : relab σ Aᴴ = (relab σ A)ᴴ := by
  unfold relab; rw [Matrix.conjTranspose_reindex]

theorem relab_add (σ : X' ≃ X) (A B : Op X) : relab σ (A + B) = relab σ A + relab σ B := by
  ext i j; rfl

theorem relab_sub (σ : X' ≃ X) (A B : Op X) : relab σ (A - B) = relab σ A - relab σ B := by
  ext i j; rfl

theorem relab_smul (σ : X' ≃ X) (c : ℂ) (A : Op X) : relab σ (c • A) = c • relab σ A := by
  ext i j; rfl

theorem relab_sum {ι : Type} (s : Finset ι) (σ : X' ≃ X) (A : ι → Op X) :
    relab σ (∑ i ∈ s, A i) = ∑ i ∈ s, relab σ (A i) := by
  ext i j; simp only [relab_apply, Matrix.sum_apply]

theorem relab_symm_relab (σ : X' ≃ X) (A : Op X) : relab σ.symm (relab σ A) = A := by
  ext x y
  simp only [relab_apply]
  congr 1 <;> funext q <;> simp [bE_symm_apply]

theorem relab_relab_symm (σ : X' ≃ X) (A : Op X') : relab σ (relab σ.symm A) = A := by
  ext x y
  simp only [relab_apply]
  congr 1 <;> funext q <;> simp [bE_symm_apply]

theorem relab_conjBy (σ : X' ≃ X) (U ρ : Op X) : relab σ (conjBy U ρ) = conjBy (relab σ U) (relab σ ρ) := by
  unfold conjBy; rw [relab_mul, relab_mul, relab_conjTranspose]

theorem traceDist_relab (σ : X' ≃ X) (A B : Op X) : traceDist (relab σ A) (relab σ B) = traceDist A B :=
  traceDist_reindex _ A B

theorem isDensity_relab (σ : X' ≃ X) (ρ : Op X) (h : IsDensity ρ) : IsDensity (relab σ ρ) := by
  refine ⟨?_, ?_⟩
  · unfold relab
    rw [Matrix.reindex_apply]
    exact h.1.submatrix _
  · unfold relab; rw [trace_reindex']; exact h.2

theorem relab_diagonal (σ : X' ≃ X) (d : (X → Fin 2) → ℂ) :
    relab σ (Matrix.diagonal d) = Matrix.diagonal (fun x => d ((bE σ).symm x)) := by
  unfold relab
  rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

end Relab

end L4

namespace L4

section Diag
variable {X : Type} [Fintype X] [DecidableEq X]

theorem smul_diag (c : ℂ) (d : (X → Fin 2) → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun x => c * d x) := by
  rw [← Matrix.diagonal_smul]; rfl

theorem sum_diag {ι : Type} (s : Finset ι) (d : ι → (X → Fin 2) → ℂ) :
    ∑ i ∈ s, Matrix.diagonal (d i) = Matrix.diagonal (fun x => ∑ i ∈ s, d i x) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem evolve_diag (τ : ℝ) (d : (X → Fin 2) → ℂ) :
    evolve τ (Matrix.diagonal d) = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * τ) * d x)) := by
  unfold evolve
  rw [smul_diag, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem list_prod_diag (l : List ((X → Fin 2) → ℂ)) :
    (l.map Matrix.diagonal).prod = Matrix.diagonal (fun x => (l.map (fun d => d x)).prod) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    simp

theorem ofFn_reverse_prod_diag {t : ℕ} (d : Fin t → (X → Fin 2) → ℂ) :
    (List.ofFn fun b => Matrix.diagonal (d b)).reverse.prod = Matrix.diagonal (fun x => ∏ b, d b x) := by
  have h : (List.ofFn fun b => Matrix.diagonal (d b)).reverse = ((List.ofFn d).reverse.map Matrix.diagonal) := by
    rw [List.map_reverse, List.map_ofFn]; rfl
  rw [h, list_prod_diag]
  congr 1; funext x
  rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
  rfl

end Diag

section GateDiag
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def ind11 (j : J) (x : J × Fin 2 → Fin 2) : ℂ := if x (j, 0) = 1 ∧ x (j, 1) = 1 then 1 else 0

theorem proj11_eq (j : J) : proj11 j = Matrix.diagonal (ind11 j) := rfl

theorem H2q_diag (a : J → ℝ) : H2q a = Matrix.diagonal (fun x => ∑ j, (a j : ℂ) * ind11 j x) := by
  unfold H2q
  simp_rw [proj11_eq, smul_diag]
  rw [sum_diag]

end GateDiag

theorem U2q_diag {L : ℕ} (a : Fin L → ℝ) :
    U2q a = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * (1 : ℝ)) * ∑ j, (a j : ℂ) * ind11 j x)) := by
  unfold U2q; rw [H2q_diag, evolve_diag]

theorem U2qTD_diag (t : ℕ) {L : ℕ} (a : Fin L → ℝ) :
    U2qTD t a = Matrix.diagonal (fun x => ∏ b : Fin t,
      Complex.exp (-(Complex.I * (1 : ℝ)) * ∑ j, (a j : ℂ) * ind11 (b, j) x)) := by
  unfold U2qTD
  have h : ∀ b : Fin t, evolve 1 (H2qBlock a b) =
      Matrix.diagonal (fun x => Complex.exp (-(Complex.I * (1 : ℝ)) * ∑ j, (a j : ℂ) * ind11 (b, j) x)) := by
    intro b
    unfold H2qBlock
    simp_rw [proj11_eq, smul_diag]
    rw [sum_diag, evolve_diag]
  simp_rw [h]
  rw [ofFn_reverse_prod_diag]

end L4

namespace L4

section GateMap
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem mem_map_symm (τ : Y ≃ X) (s : Finset X) (y : Y) :
    y ∈ s.map τ.symm.toEmbedding ↔ τ y ∈ s := by
  rw [Finset.mem_map_equiv]; simp

/-- The equivalence between the supports of a gate and of its relabelling. -/
def suppEquiv (τ : Y ≃ X) (s : Finset X) : {y // y ∈ s.map τ.symm.toEmbedding} ≃ {x // x ∈ s} where
  toFun y := ⟨τ y.1, (mem_map_symm τ s y.1).mp y.2⟩
  invFun x := ⟨τ.symm x.1, (mem_map_symm τ s _).mpr (by simpa using x.2)⟩
  left_inv y := by ext; simp
  right_inv x := by ext; simp

theorem reindex_unitary {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m)
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at *
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hU]
  exact Matrix.submatrix_one_equiv e.symm

/-- Relabel a gate along `τ : Y ≃ X`. -/
def gmap (τ : Y ≃ X) (g : Gate X) : Gate Y where
  support := g.support.map τ.symm.toEmbedding
  one_le_card := by rw [Finset.card_map]; exact g.one_le_card
  card_le_two := by rw [Finset.card_map]; exact g.card_le_two
  u := Matrix.reindex (Equiv.arrowCongr (suppEquiv τ g.support) (Equiv.refl (Fin 2))).symm
        (Equiv.arrowCongr (suppEquiv τ g.support) (Equiv.refl (Fin 2))).symm g.u
  unitary := reindex_unitary _ _ g.unitary

theorem gmap_card (τ : Y ≃ X) (g : Gate X) : (gmap τ g).support.card = g.support.card := by
  show (g.support.map τ.symm.toEmbedding).card = _
  rw [Finset.card_map]

theorem gmap_op (τ : Y ≃ X) (g : Gate X) : (gmap τ g).op = relab τ g.op := by
  ext y y'
  simp only [Gate.op, embedOp, relab_apply, Matrix.of_apply]
  have hc : (∀ q, q ∉ (gmap τ g).support → y q = y' q) ↔
      (∀ q, q ∉ g.support → (bE τ).symm y q = (bE τ).symm y' q) := by
    constructor
    · intro h q hq
      simp only [bE_symm_apply]
      apply h
      show τ.symm q ∉ g.support.map τ.symm.toEmbedding
      rw [mem_map_symm]; simpa using hq
    · intro h q hq
      have hq' : τ q ∉ g.support := by
        intro hm; apply hq
        show q ∈ g.support.map τ.symm.toEmbedding
        rw [mem_map_symm]; exact hm
      have := h (τ q) hq'
      simpa [bE_symm_apply] using this
  by_cases h : ∀ q, q ∉ (gmap τ g).support → y q = y' q
  · rw [if_pos h, if_pos (hc.mp h)]
    rfl
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

theorem relab_list_prod (τ : Y ≃ X) (l : List (Op X)) : relab τ l.prod = (l.map (relab τ)).prod := by
  induction l with
  | nil => simp [relab_one]
  | cons A l ih => rw [List.prod_cons, relab_mul, ih, List.map_cons, List.prod_cons]

/-- Relabel a circuit. -/
def cmap (τ : Y ≃ X) (c : Circuit X) : Circuit Y := c.map (gmap τ)

theorem cmap_unitary (τ : Y ≃ X) (c : Circuit X) : (cmap τ c).unitary = relab τ c.unitary := by
  unfold Circuit.unitary cmap
  rw [relab_list_prod, List.map_map, List.map_reverse, List.map_map]
  have h : (Gate.op ∘ gmap τ) = (relab τ ∘ Gate.op) := funext (fun g => gmap_op τ g)
  rw [h]

theorem cmap_count (τ : Y ≃ X) (c : Circuit X) : (cmap τ c).twoQubitCount = c.twoQubitCount := by
  unfold Circuit.twoQubitCount cmap
  rw [List.countP_map]
  congr 1
  funext g
  simp [gmap_card]

end GateMap

section Ancilla
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

theorem relab_withZeroAncilla (σ : X' ≃ X) (m : ℕ) (ρ : Op X) :
    relab (σ.sumCongr (Equiv.refl (Fin m))) (withZeroAncilla m ρ) = withZeroAncilla m (relab σ ρ) := by
  ext y y'
  simp only [relab_apply, withZeroAncilla, Matrix.of_apply, bE_symm_apply]
  simp [Equiv.sumCongr_symm, bE_symm_apply]
  rfl

theorem traceAncilla_relab (σ : X' ≃ X) (m : ℕ) (M : Op (X ⊕ Fin m)) :
    traceAncilla m (relab (σ.sumCongr (Equiv.refl (Fin m))) M) = relab σ (traceAncilla m M) := by
  ext x y
  simp only [traceAncilla, relab_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 1 <;> funext q <;> rcases q with q | q <;> simp [bE_symm_apply, Equiv.sumCongr_symm]

theorem dilation_relab (σ : X' ≃ X) {m : ℕ} (W : Circuit (X ⊕ Fin m)) (ρ : Op X) :
    dilationChannel (cmap (σ.sumCongr (Equiv.refl (Fin m))) W) (relab σ ρ) =
      relab σ (dilationChannel W ρ) := by
  unfold dilationChannel
  rw [cmap_unitary, ← relab_withZeroAncilla, ← relab_conjTranspose, ← relab_mul, ← relab_mul,
    traceAncilla_relab]

theorem isGateChannel_relab (σ : X' ≃ X) (G : ℕ) (E : Op X → Op X) (hE : IsGateChannel G E) :
    IsGateChannel G (fun ρ' => relab σ (E (relab σ.symm ρ'))) := by
  obtain ⟨k, p, m, W, hp0, hp1, hG, hEq⟩ := hE
  refine ⟨k, p, m, fun r => cmap (σ.sumCongr (Equiv.refl (Fin (m r)))) (W r), hp0, hp1,
    fun r => by rw [cmap_count]; exact hG r, fun ρ' => ?_⟩
  show relab σ (E (relab σ.symm ρ')) = _
  rw [hEq, relab_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [relab_smul, ← dilation_relab, relab_relab_symm]

end Ancilla

end L4

namespace L4

theorem tailMass_nonneg {L : ℕ} (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (K : ℕ) : 0 ≤ tailMass a K :=
  Finset.sum_nonneg (fun i _ => ha i)

theorem tailMass_top {L : ℕ} (a : Fin L → ℝ) : tailMass a L = 0 := by
  unfold tailMass
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact absurd i.2 (not_lt.mpr hi)

theorem splitCost_le {L : ℕ} (a : Fin L → ℝ) (t ϵ : ℝ) (K : ℕ) (hK : K ≤ L) :
    splitCost a t ϵ ≤ (K : ℝ) * t + t ^ 2 * tailMass a K ^ 2 / ϵ := by
  unfold splitCost
  exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))


end L4

namespace T1

theorem traceNorm_eq_of {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (h : Bᴴ * B = Aᴴ * A) : traceNorm B = traceNorm A := by
  unfold traceNorm
  exact L4.sum_eig_of_eq _ _ _ _ (Equiv.refl _) (by rw [Matrix.reindex_refl_refl]; exact h)
    (fun x => Real.sqrt x)

theorem traceDist_comm' {X : Type} [Fintype X] [DecidableEq X] (A B : Op X) :
    traceDist A B = traceDist B A := by
  unfold traceDist
  have h : (B - A)ᴴ * (B - A) = (A - B)ᴴ * (A - B) := by
    rw [show B - A = -(A - B) by abel, Matrix.conjTranspose_neg, neg_mul_neg]
  rw [traceNorm_eq_of (A - B) (B - A) h]

theorem opNorm_proj {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (hH : Pᴴ = P)
    (hI : P * P = P) (h0 : P ≠ 0) : opNorm P = 1 := by
  unfold opNorm
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P with hT
  have hstar : star T = T := by rw [hT, ← map_star, Matrix.star_eq_conjTranspose, hH]
  have hmul : T * T = T := by rw [hT, ← map_mul, hI]
  have h1 : ‖T‖ * ‖T‖ = ‖T‖ := by rw [← CStarRing.norm_star_mul_self, hstar, hmul]
  have hne : T ≠ 0 := by
    intro h; apply h0
    rw [hT] at h
    exact (map_eq_zero_iff _ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective).mp h
  have hpos : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  exact mul_left_cancel₀ hpos (by rw [h1, mul_one])

theorem opNorm_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (P : Matrix ι ι ℂ) :
    opNorm (c • P) = ‖c‖ * opNorm P := by
  unfold opNorm
  rw [map_smul, norm_smul]

theorem diag_embed {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) (f : (S → Fin 2) → ℂ) :
    Matrix.diagonal (fun x : X → Fin 2 => f (fun q : S => x q)) = embedOp S (Matrix.diagonal f) := by
  ext x y
  simp only [embedOp, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have key : ¬ ((∀ q, q ∉ S → x q = y q) ∧ (fun q : S => x q) = (fun q : S => y q)) := by
      rintro ⟨h1, h2⟩; apply hxy; funext q
      by_cases hq : q ∈ S
      · exact congrFun h2 ⟨q, hq⟩
      · exact h1 q hq
    by_cases h1 : ∀ q, q ∉ S → x q = y q
    · rw [if_pos h1, if_neg (fun h2 => key ⟨h1, h2⟩)]
    · rw [if_neg h1]

theorem isLocal_pair {X : Type} [Fintype X] [DecidableEq X] (q0 q1 : X) (c : ℂ) :
    IsLocal 2 (Matrix.diagonal (fun x : X → Fin 2 => if x q0 = 1 ∧ x q1 = 1 then c else 0)) :=
  ⟨{q0, q1}, Finset.card_le_two, _,
    diag_embed {q0, q1} (fun z => if z ⟨q0, by simp⟩ = 1 ∧ z ⟨q1, by simp⟩ = 1 then c else 0)⟩

theorem combine (Ct C₁ C₂ C₃ : ℝ) (hCt : 0 < Ct) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (G x y : ℝ), 0 ≤ y → Ct * y ≤ G + 1 →
      C₂ * x - C₃ * y ≤ G + C₁ → c * (x + y) ≤ G + C := by
  set A := 1 / C₂ + (C₃ / C₂ + 1) / Ct with hAdef
  set B := C₁ / C₂ + (C₃ / C₂ + 1) / Ct with hBdef
  have hA : 0 < A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨1 / A, by positivity, B / A, by positivity, ?_⟩
  intro G x y hy h6 h7
  have hx : x ≤ (G + C₁ + C₃ * y) / C₂ := by rw [le_div_iff₀ hC₂]; linarith
  have hy' : y ≤ (G + 1) / Ct := by rw [le_div_iff₀ hCt]; linarith
  have key : x + y ≤ A * G + B := by
    have e1 : (G + C₁ + C₃ * y) / C₂ + y = G / C₂ + C₁ / C₂ + (C₃ / C₂ + 1) * y := by
      field_simp; ring
    have e2 : (C₃ / C₂ + 1) * y ≤ (C₃ / C₂ + 1) * ((G + 1) / Ct) :=
      mul_le_mul_of_nonneg_left hy' (by positivity)
    have e3 : A * G + B = G / C₂ + C₁ / C₂ + (C₃ / C₂ + 1) * ((G + 1) / Ct) := by
      rw [hAdef, hBdef]; field_simp; ring
    linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hA]
  have : (G + B / A) * A = A * G + B := by field_simp
  linarith

theorem unit_gate_bound :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ ϵ₀ > (0 : ℝ),
        ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
        ∀ (G : ℕ) (E : Op (Fin L × Fin 2) → Op (Fin L × Fin 2)), IsGateChannel G E →
        (∀ ρ, IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ) →
        c * splitCost a 1 ϵ ≤ (G : ℝ) + C := by
  obtain ⟨ϵ₆, hϵ₆, Ct, hCt, h6⟩ := HamSimOptLB.lemma_6
  obtain ⟨ϵ₇, hϵ₇, C₁, hC₁, C₂, hC₂, C₃, hC₃, h7⟩ := HamSimOptLB.lemma_7
  obtain ⟨c, hc, C, hC, hcomb⟩ := combine Ct C₁ C₂ C₃ hCt hC₁ hC₂ hC₃
  refine ⟨c, hc, C, hC, min ϵ₆ ϵ₇, lt_min hϵ₆ hϵ₇, ?_⟩
  intro L a ha ϵ hϵ hϵ₀ G E hE happrox
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image (Finset.range (L + 1))
    (fun K : ℕ => (K : ℝ) + tailMass a K ^ 2 / ϵ) ⟨0, by simp⟩
  have hKL : K ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hKmem)
  have hK : IsSplitArgmin a ϵ K :=
    ⟨hKL, fun K' hK' => hKmin K' (Finset.mem_range.mpr (Nat.lt_succ_of_le hK'))⟩
  have e6 := h6 L a ha ϵ hϵ (lt_of_lt_of_le hϵ₀ (min_le_left _ _)) G E hE happrox K hK
  have e7 := h7 L a ha ϵ hϵ (lt_of_lt_of_le hϵ₀ (min_le_right _ _)) G E hE happrox K hK
  have hsc := L4.splitCost_le a 1 ϵ K hKL
  have hy : 0 ≤ tailMass a K ^ 2 / ϵ := by positivity
  have hfin := hcomb G (K : ℝ) (tailMass a K ^ 2 / ϵ) hy (by rw [← mul_div_assoc]; exact e6)
    (by rw [← mul_div_assoc]; exact e7)
  calc c * splitCost a 1 ϵ ≤ c * ((K : ℝ) + tailMass a K ^ 2 / ϵ) := by
        apply mul_le_mul_of_nonneg_left _ hc.le; simpa using hsc
    _ ≤ G + C := hfin

theorem td_gate_bound :
    ∃ c' > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ ϵ₀' > (0 : ℝ),
        ∀ t : ℕ, 1 ≤ t → ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀' →
        ∀ (G : ℕ) (E : Op ((Fin t × Fin L) × Fin 2) → Op ((Fin t × Fin L) × Fin 2)),
        IsGateChannel G E →
        (∀ ρ, IsDensity ρ → traceDist (conjBy (U2qTD t a) ρ) (E ρ) ≤ ϵ) →
        c' * splitCost a (t : ℝ) ϵ ≤ (G : ℝ) + C' :=
  HamSimOptLB.lemma_4.1 unit_gate_bound

end T1

namespace T1

/-- The labelling of the `2TL` qubits `Fin (T * L * 2)` as pairs `(A_{(b,j)}, B_{(b,j)})`. -/
def eY (T L : ℕ) : Fin (T * L * 2) ≃ (Fin T × Fin L) × Fin 2 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))

/-- Qubit `i` of pair `(b, j)`. -/
def qb (T L : ℕ) (b : Fin T) (j : Fin L) (i : Fin 2) : Fin (T * L * 2) := (eY T L).symm ((b, j), i)

/-- Indicator of `|11⟩` on pair `(b, j)`. -/
noncomputable def indq (T L : ℕ) (b : Fin T) (j : Fin L) (x : Fin (T * L * 2) → Fin 2) : ℂ :=
  if x (qb T L b j 0) = 1 ∧ x (qb T L b j 1) = 1 then 1 else 0

/-- The projector `|11⟩⟨11|` on pair `(b, j)`. -/
noncomputable def Dp (T L : ℕ) (b : Fin T) (j : Fin L) : Op (Fin (T * L * 2)) :=
  Matrix.diagonal (indq T L b j)

/-- The block `⌈τ T / t⌉ - 1` (clamped) containing the time `τ`. -/
noncomputable def blk (T : ℕ) (hT : 0 < T) (t τ : ℝ) : Fin T :=
  ⟨min (⌈τ * T / t⌉₊ - 1) (T - 1), by omega⟩

/-- The hard time-dependent instance: `T` blocks of duration `t / T`, block `b` carrying
`∑_j a_j |11⟩⟨11|_{(b,j)}`. -/
noncomputable def ham1 (T L : ℕ) (hT : 0 < T) (t : ℝ) : PWHamiltonian (Fin (T * L * 2)) L where
  m := T
  τs := fun k => (k : ℝ) * (t / T)
  h := fun τ j => Dp T L (blk T hT t τ) j

theorem blk_eq (T : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) (k : Fin T) (τ : ℝ)
    (h1 : (k : ℝ) * (t / T) < τ) (h2 : τ ≤ ((k : ℝ) + 1) * (t / T)) : blk T hT t τ = k := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hx1 : (k : ℝ) < τ * T / t := by
    rw [lt_div_iff₀ ht]
    calc (k : ℝ) * t = (k * (t / T)) * T := by field_simp
      _ < τ * T := mul_lt_mul_of_pos_right h1 hT'
  have hx2 : τ * T / t ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ ht]
    calc τ * T ≤ (((k : ℝ) + 1) * (t / T)) * T := mul_le_mul_of_nonneg_right h2 hT'.le
      _ = ((k : ℝ) + 1) * t := by field_simp
  have hc : ⌈τ * T / t⌉₊ = (k : ℕ) + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · simpa using hx1
    · exact_mod_cast hx2
  apply Fin.ext
  show min (⌈τ * T / t⌉₊ - 1) (T - 1) = (k : ℕ)
  rw [hc]
  have := k.isLt
  omega

theorem Dp_herm (T L : ℕ) (b : Fin T) (j : Fin L) : (Dp T L b j).IsHermitian := by
  unfold Dp
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext x
  simp only [Pi.star_apply, indq]
  split_ifs <;> simp

theorem Dp_idem (T L : ℕ) (b : Fin T) (j : Fin L) : Dp T L b j * Dp T L b j = Dp T L b j := by
  unfold Dp
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  simp only [indq]
  split_ifs <;> simp

theorem Dp_ne (T L : ℕ) (b : Fin T) (j : Fin L) : Dp T L b j ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 1)) (fun _ => 1)
  simp [Dp, indq] at this

theorem Dp_norm (T L : ℕ) (b : Fin T) (j : Fin L) : opNorm (Dp T L b j) = 1 :=
  opNorm_proj _ (Dp_herm T L b j) (Dp_idem T L b j) (Dp_ne T L b j)

theorem Dp_local (T L : ℕ) (b : Fin T) (j : Fin L) : IsLocal 2 (Dp T L b j) :=
  isLocal_pair (qb T L b j 0) (qb T L b j 1) 1

theorem qb_ne (T L : ℕ) (b : Fin T) (j₁ j₂ : Fin L) (hne : j₁ ≠ j₂) (i i' : Fin 2) :
    qb T L b j₁ i ≠ qb T L b j₂ i' := by
  intro heq
  apply hne
  have := (eY T L).symm.injective heq
  simp only [Prod.mk.injEq] at this
  exact this.1.2

theorem Dp_inj (T L : ℕ) (b : Fin T) : Function.Injective (fun j => Dp T L b j) := by
  intro j₁ j₂ h
  by_contra hne
  let x : Fin (T * L * 2) → Fin 2 :=
    fun q => if q = qb T L b j₂ 0 ∨ q = qb T L b j₂ 1 then 1 else 0
  have h1 := congrFun (congrFun h x) x
  simp only [Dp, Matrix.diagonal_apply_eq, indq] at h1
  have hx0 : x (qb T L b j₁ 0) = 0 := by
    simp only [x]
    rw [if_neg]
    rintro (h' | h')
    · exact qb_ne T L b j₁ j₂ hne 0 0 h'
    · exact qb_ne T L b j₁ j₂ hne 0 1 h'
  have hx2 : x (qb T L b j₂ 0) = 1 ∧ x (qb T L b j₂ 1) = 1 := by
    simp only [x]; simp
  rw [if_neg (by rw [hx0]; simp), if_pos hx2] at h1
  exact zero_ne_one h1

theorem ham1_admissible (T L : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) :
    (ham1 T L hT t).IsAdmissible t := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((0 : Fin (T + 1)) : ℕ) * (t / T) = 0
    simp
  · show ((Fin.last T : Fin (T + 1)) : ℕ) * (t / T) = t
    simp only [Fin.val_last]
    field_simp
  · intro k k' hkk'
    show ((k : ℕ) : ℝ) * (t / T) < ((k' : ℕ) : ℝ) * (t / T)
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact_mod_cast hkk'
  · intro k τ hτ
    show (fun j => Dp T L (blk T hT t τ) j) = (fun j => Dp T L (blk T hT t
      (((k.succ : Fin (T + 1)) : ℕ) * (t / T))) j)
    have hk1 : (((k.castSucc : Fin (T + 1)) : ℕ) : ℝ) = (k : ℝ) := by simp
    have hk2 : (((k.succ : Fin (T + 1)) : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
    obtain ⟨hτ1, hτ2⟩ := hτ
    change ((k.castSucc : Fin (T + 1)) : ℕ) * (t / T) < τ at hτ1
    change τ ≤ ((k.succ : Fin (T + 1)) : ℕ) * (t / T) at hτ2
    rw [hk1] at hτ1
    rw [hk2] at hτ2
    rw [hk2, blk_eq T hT t ht k τ hτ1 hτ2,
      blk_eq T hT t ht k (((k : ℝ) + 1) * (t / T)) (by nlinarith) le_rfl]
  · intro τ _ j
    exact ⟨Dp_herm T L _ j, Dp_norm T L _ j, Dp_local T L _ j⟩
  · intro τ _
    exact Dp_inj T L _

end T1

namespace T1

theorem ham1_term (T L : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) (a : Fin L → ℝ) (k : Fin T) :
    evolve ((ham1 T L hT t).τs k.succ - (ham1 T L hT t).τs k.castSucc)
      ((ham1 T L hT t).ham a ((ham1 T L hT t).τs k.succ)) =
    Matrix.diagonal (fun x => Complex.exp (-(Complex.I * ((t / T : ℝ) : ℂ)) *
      ∑ j, (a j : ℂ) * indq T L k j x)) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hk2 : (((k.succ : Fin (T + 1)) : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
  have hd : (ham1 T L hT t).τs k.succ - (ham1 T L hT t).τs k.castSucc = t / T := by
    show (((k.succ : Fin (T + 1)) : ℕ) : ℝ) * (t / T) -
      (((k.castSucc : Fin (T + 1)) : ℕ) : ℝ) * (t / T) = t / T
    rw [hk2]; simp; ring
  have hb : blk T hT t ((ham1 T L hT t).τs k.succ) = k := by
    show blk T hT t ((((k.succ : Fin (T + 1)) : ℕ) : ℝ) * (t / T)) = k
    rw [hk2]
    exact blk_eq T hT t ht k _ (by nlinarith [show (0:ℝ) < t / T by positivity]) le_rfl
  rw [hd]
  have hham : (ham1 T L hT t).ham a ((ham1 T L hT t).τs k.succ) =
      Matrix.diagonal (fun x => ∑ j, (a j : ℂ) * indq T L k j x) := by
    unfold PWHamiltonian.ham
    show ∑ j, ((a j : ℝ) : ℂ) • Dp T L (blk T hT t ((ham1 T L hT t).τs k.succ)) j = _
    rw [hb]
    simp_rw [Dp, L4.smul_diag]
    rw [L4.sum_diag]
  rw [hham, L4.evolve_diag]

theorem ham1_evolution (T L : ℕ) (hT : 0 < T) (t : ℝ) (ht : 0 < t) (a : Fin L → ℝ) :
    L4.relab (eY T L).symm ((ham1 T L hT t).evolution a) = U2qTD T (fun j => (t / T) * a j) := by
  unfold PWHamiltonian.evolution
  have h : (List.ofFn fun k : Fin (ham1 T L hT t).m =>
      evolve ((ham1 T L hT t).τs k.succ - (ham1 T L hT t).τs k.castSucc)
        ((ham1 T L hT t).ham a ((ham1 T L hT t).τs k.succ))) =
      List.ofFn (fun k : Fin T => Matrix.diagonal (fun x => Complex.exp
        (-(Complex.I * ((t / T : ℝ) : ℂ)) * ∑ j, (a j : ℂ) * indq T L k j x))) :=
    congrArg List.ofFn (funext (fun k => ham1_term T L hT t ht a k))
  rw [h, L4.ofFn_reverse_prod_diag, L4.relab_diagonal, L4.U2qTD_diag]
  congr 1; funext y
  refine Finset.prod_congr rfl (fun b _ => ?_)
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hi : indq T L b j ((L4.bE (eY T L).symm).symm y) = L4.ind11 (b, j) y := by
    simp [indq, L4.ind11, L4.bE_symm_apply, qb]
  rw [hi]
  push_cast
  ring

theorem tail_scale {L : ℕ} (a : Fin L → ℝ) (s : ℝ) (K : ℕ) :
    tailMass (fun j => s * a j) K = s * tailMass a K := by
  unfold tailMass; rw [Finset.mul_sum]

theorem tail_zero {L : ℕ} (a : Fin L → ℝ) : tailMass a 0 = ∑ i, a i := by
  unfold tailMass; simp

theorem cost_le (L T : ℕ) (a : Fin L → ℝ) (t ϵ : ℝ) (hϵ : 0 < ϵ) (ht : 0 < t) (hTt : t ≤ T) :
    splitCost a t ϵ ≤ splitCost (fun j => (t / T) * a j) (T : ℝ) ϵ := by
  have hT : (0:ℝ) < T := lt_of_lt_of_le ht hTt
  conv_rhs => unfold splitCost
  apply Finset.le_inf'
  intro K hK
  have hKL : K ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
  refine le_trans (L4.splitCost_le a t ϵ K hKL) ?_
  rw [tail_scale]
  have e : (T : ℝ) ^ 2 * (t / T * tailMass a K) ^ 2 / ϵ = t ^ 2 * tailMass a K ^ 2 / ϵ := by
    field_simp
  rw [e]
  have : (K : ℝ) * t ≤ (K : ℝ) * T := mul_le_mul_of_nonneg_left hTt (Nat.cast_nonneg K)
  linarith

theorem cost_ge (L T : ℕ) (a : Fin L → ℝ) (ha : ∑ i, a i = 1) (t ϵ : ℝ) (hϵ : 0 < ϵ)
    (ht : 1 ≤ t) (hTt : t ≤ T) :
    min (T : ℝ) (1 / ϵ) ≤ splitCost (fun j => (t / T) * a j) (T : ℝ) ϵ := by
  have hT : (0:ℝ) < T := by linarith
  unfold splitCost
  apply Finset.le_inf'
  intro K _
  rw [tail_scale]
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0
    rw [tail_zero, ha]
    have e : (T : ℝ) ^ 2 * (t / T * 1) ^ 2 / ϵ = t ^ 2 / ϵ := by field_simp
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [e]
    refine le_trans (min_le_right _ _) ?_
    apply div_le_div_of_nonneg_right _ hϵ.le
    nlinarith
  · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have h2 : 0 ≤ (T : ℝ) ^ 2 * (t / T * tailMass a K) ^ 2 / ϵ := by positivity
    refine le_trans (min_le_left _ _) ?_
    nlinarith

theorem hard_scale {L T : ℕ} (a : Fin L → ℝ) (ha : IsCoeffVec a) (t : ℝ) (ht : 0 < t)
    (hTt : t ≤ T) : IsHardCoeff (fun j => (t / T) * a j) := by
  obtain ⟨h1, h2, h3⟩ := ha
  have hT : (0:ℝ) < T := lt_of_lt_of_le ht hTt
  have hs0 : 0 < t / T := by positivity
  have hs1 : t / T ≤ 1 := by rw [div_le_one hT]; exact hTt
  have hle : ∀ i, a i ≤ 1 := by
    intro i; rw [← h3]; exact Finset.single_le_sum (fun j _ => (h2 j).le) (Finset.mem_univ i)
  refine ⟨?_, fun i => mul_pos hs0 (h2 i), fun i => ?_⟩
  · intro i j hij; exact mul_le_mul_of_nonneg_left (h1 hij) hs0.le
  · have : t / T * a i ≤ 1 := by
      calc t / T * a i ≤ 1 * 1 := mul_le_mul hs1 (hle i) (h2 i).le zero_le_one
        _ = 1 := by ring
    have hpi : (1:ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    linarith

end T1

open T1 in
theorem solution :
    ∃ c > (0 : ℝ), ∃ ϵ₀ > (0 : ℝ), ∀ (L : ℕ) (a : Fin L → ℝ), IsCoeffVec a →
      ∀ t : ℝ, 1 ≤ t → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
      ∃ (n : ℕ) (H : PWHamiltonian (Fin n) L), H.IsAdmissible t ∧
        ∀ (G : ℕ) (E : Op (Fin n) → Op (Fin n)), IsGateChannel G E →
          (∀ ρ : Op (Fin n), IsDensity ρ → traceDist (E ρ) (conjBy (H.evolution a) ρ) ≤ ϵ) →
          c * splitCost a t ϵ ≤ (G : ℝ) := by
  obtain ⟨c', hc', C', hC', ϵ₀', hϵ₀', hTB⟩ := td_gate_bound
  refine ⟨c' / (1 + C'), by positivity, min ϵ₀' (c' / (C' + 1)),
    lt_min hϵ₀' (by positivity), ?_⟩
  intro L a ha t ht ϵ hϵ hϵ₀
  set T : ℕ := ⌈max t (C' / c' + 1)⌉₊ with hTdef
  have hTt : t ≤ (T : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hTC : C' / c' + 1 ≤ (T : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hTpos : 0 < T := by
    have : (0 : ℝ) < T := by linarith
    exact_mod_cast this
  have ht0 : 0 < t := by linarith
  refine ⟨T * L * 2, ham1 T L hTpos t, ham1_admissible T L hTpos t ht0, ?_⟩
  intro G E hE happrox
  have hE' := L4.isGateChannel_relab (eY T L).symm G E hE
  have hbound := hTB T (by omega) L (fun j => (t / T) * a j) (hard_scale a ha t ht0 hTt) ϵ hϵ
    (lt_of_lt_of_le hϵ₀ (min_le_left _ _)) G _ hE' ?_
  · have hle := cost_le L T a t ϵ hϵ ht0 hTt
    have hge := cost_ge L T a ha.2.2 t ϵ hϵ ht hTt
    have hϵc : ϵ < c' / (C' + 1) := lt_of_lt_of_le hϵ₀ (min_le_right _ _)
    have hG1 : (1 : ℝ) ≤ G := by
      by_contra hlt0
      have hlt : (G : ℝ) < 1 := not_le.mp hlt0
      have hG0 : G = 0 := by
        rcases Nat.eq_zero_or_pos G with h | h
        · exact h
        · exfalso
          have : (1:ℝ) ≤ G := by exact_mod_cast h
          linarith
      have h1 : C' < c' * (T : ℝ) := by
        have h' := mul_le_mul_of_nonneg_left hTC hc'.le
        have e : c' * (C' / c' + 1) = C' + c' := by field_simp
        linarith
      have h2 : C' < c' * (1 / ϵ) := by
        rw [lt_div_iff₀ (by positivity)] at hϵc
        rw [mul_one_div, lt_div_iff₀ hϵ]
        nlinarith
      have h3 : C' < c' * min (T : ℝ) (1 / ϵ) := by
        rcases min_cases (T : ℝ) (1 / ϵ) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> assumption
      have h4 : c' * min (T : ℝ) (1 / ϵ) ≤ c' * splitCost (fun j => (t / T) * a j) (T : ℝ) ϵ :=
        mul_le_mul_of_nonneg_left hge hc'.le
      rw [hG0] at hbound
      simp only [Nat.cast_zero, zero_add] at hbound
      linarith
    have hsc : c' * splitCost a t ϵ ≤ G + C' :=
      le_trans (mul_le_mul_of_nonneg_left hle hc'.le) hbound
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · intro ρ' hρ'
    have hρ := L4.isDensity_relab (eY T L).symm.symm ρ' hρ'
    have hA := happrox _ hρ
    show traceDist (conjBy (U2qTD T (fun j => (t / T) * a j)) ρ')
      (L4.relab (eY T L).symm (E (L4.relab (eY T L).symm.symm ρ'))) ≤ ϵ
    have e1 : conjBy (U2qTD T (fun j => (t / T) * a j)) ρ' = L4.relab (eY T L).symm
        (conjBy ((ham1 T L hTpos t).evolution a) (L4.relab (eY T L).symm.symm ρ')) := by
      rw [L4.relab_conjBy, ham1_evolution T L hTpos t ht0 a, L4.relab_relab_symm]
    rw [e1, L4.traceDist_relab, traceDist_comm']
    exact hA
