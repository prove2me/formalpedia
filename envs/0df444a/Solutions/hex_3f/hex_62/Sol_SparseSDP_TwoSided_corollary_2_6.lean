-- Prove2me | solution 1 for SparseSDP.TwoSided.corollary_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:56:35.449647+00:00
-- url     : https://prove2.me/submissions/ba1c2cd0-72a7-46e8-998d-d63a27b603df

import Theorems.hex_25.hex_91.Thm_SparseSDP_TwoSided_proposition_2_4
import Definitions.hex_3d.hex_6c.Def_SparseSDP_TwoSided_gappedSearch
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace SparseSDP.TwoSided

lemma eigset_eq_spectrum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    {μ : ℝ | ∃ v : ι → 𝕜, v ≠ 0 ∧ A *ᵥ v = (μ : 𝕜) • v} = spectrum ℝ A := by
  ext μ
  rw [← spectrum.algebraMap_mem_iff 𝕜, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

lemma lamMax_eq_sSup_spectrum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : lamMax A = sSup (spectrum ℝ A) := by
  rw [lamMax, eigset_eq_spectrum]

lemma le_lamMax_one {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) :
    A ≤ (lamMax A) • (1 : Matrix ι ι 𝕜) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  apply le_algebraMap_of_spectrum_le (R := ℝ) (ha := hA)
  intro x hx
  rw [lamMax_eq_sSup_spectrum]
  have hbd : BddAbove (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddAbove
  exact le_csSup hbd hx

lemma trace_mul_psd {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hC]
  change 0 ≤ RCLike.re (A * (Cᴴ * C)).trace
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (RCLike.nonneg_iff.mp ((hA.mul_mul_conjTranspose_same C).trace_nonneg)).1

lemma hs_spectral_bound {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hX : X.PosSemidef) :
    hs A X ≤ lamMax A * RCLike.re X.trace := by
  have hpos := trace_mul_psd (Matrix.le_iff.mp (le_lamMax_one A hA)) hX
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, map_sub, RCLike.smul_re] at hpos
  simpa only [hs, hA.eq] using (sub_nonneg.mp hpos)

lemma hs_add_l {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (A B X : Matrix ι ι 𝕜) : hs (A+B) X = hs A X + hs B X := by
  simp [hs, Matrix.add_mul]
lemma hs_sub_l {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (A B X : Matrix ι ι 𝕜) : hs (A-B) X = hs A X - hs B X := by
  simp [hs, Matrix.sub_mul]
lemma hs_smul_l {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (a : ℝ) (A X : Matrix ι ι 𝕜) : hs (a • A) X = a * hs A X := by
  simp [hs, Matrix.smul_mul, RCLike.smul_re]
lemma hs_sum_l {𝕜 : Type*} [RCLike 𝕜] {ι k : Type*} [Fintype ι] [Fintype k]
    (A : k → Matrix ι ι 𝕜) (X : Matrix ι ι 𝕜) :
    hs (∑ j, A j) X = ∑ j, hs (A j) X := by
  simp [hs, Matrix.conjTranspose_sum, Matrix.sum_mul]
lemma hs_one {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι 𝕜) : hs 1 X = RCLike.re X.trace := by
  simp [hs]
lemma hs_block {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (C : Matrix ι ι 𝕜) (Y : Matrix (ι ⊕ Unit) (ι ⊕ Unit) 𝕜) :
    hs (Matrix.fromBlocks C 0 0 0) Y = hs C Y.toBlocks₁₁ := by
  simp [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.conjTranspose_apply, Matrix.toBlocks₁₁]

lemma hs_D0 {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (C : Matrix (Fin n) (Fin n) 𝕜)
    (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (R g : ℝ)
    (hR : R ≠ 0) (hY : RCLike.re Y.trace = R) :
    hs (D0 C R g) Y = hs C Y.toBlocks₁₁ - g := by
  rw [D0, hs_sub_l, hs_block, hs_smul_l, hs_one, hY, div_mul_cancel₀ _ hR]
lemma hs_Dj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (R b : ℝ)
    (hR : R ≠ 0) (hY : RCLike.re Y.trace = R) :
    hs (Dj A b R) Y = b - hs A Y.toBlocks₁₁ := by
  rw [Dj, hs_sub_l, hs_block, hs_smul_l, hs_one, hY, div_mul_cancel₀ _ hR]

lemma trace_block_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜} (hY : Y.PosSemidef) :
    RCLike.re Y.toBlocks₁₁.trace ≤ RCLike.re Y.trace := by
  have h := (RCLike.nonneg_iff.mp (hY.diag_nonneg (i := Sum.inr ()))).1
  simpa [Matrix.trace, Matrix.diag, Matrix.toBlocks₁₁, Fintype.sum_sum_type,
    map_sum, map_add] using h

lemma minOver_le_weighted {k : ℕ} [NeZero k] (f p : Fin k → ℝ)
    (hp : p ∈ Simplex k 1) : minOver f ≤ ∑ j, p j * f j := by
  calc
    _ = ∑ j, p j * minOver f := by rw [← Finset.sum_mul, hp.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.inf'_le _ (Finset.mem_univ j)) (hp.1 j)

lemma adj_isHermitian {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {k : ℕ}
    (A : Fin k → Matrix ι ι 𝕜) (hA : ∀ j, (A j).IsHermitian) (p : Fin k → ℝ) :
    (adj A p).IsHermitian := by
  unfold adj
  exact isSelfAdjoint_sum _ (fun j _ => (hA j).smul (IsSelfAdjoint.all _))

lemma hs_adj {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {k : ℕ}
    (A : Fin k → Matrix ι ι 𝕜) (p : Fin k → ℝ) (X : Matrix ι ι 𝕜) :
    hs (adj A p) X = ∑ j, p j * hs (A j) X := by
  rw [adj, hs_sum_l]
  simp_rw [hs_smul_l]

lemma payoff_upper {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} [NeZero k] (A : Fin k → Matrix ι ι 𝕜) (hA : ∀ j, (A j).IsHermitian)
    (R : ℝ) (X : Matrix ι ι 𝕜) (p : Fin k → ℝ) (hX : X ∈ Spect R)
    (hp : p ∈ Simplex k 1) :
    minOver (fun j => hs (A j) X) ≤ R * lamMax (adj A p) := by
  calc
    _ ≤ ∑ j, p j * hs (A j) X := minOver_le_weighted _ _ hp
    _ = hs (adj A p) X := (hs_adj A p X).symm
    _ ≤ _ := by simpa only [hX.2, mul_comm] using hs_spectral_bound (adj_isHermitian A hA p) hX.1

lemma saddle_sandwich {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} [NeZero k] (A : Fin k → Matrix ι ι 𝕜) (hA : ∀ j, (A j).IsHermitian)
    (R : ℝ) (X : Matrix ι ι 𝕜) (p : Fin k → ℝ) (hX : X ∈ Spect R)
    (hp : p ∈ Simplex k 1) :
    minOver (fun j => hs (A j) X) ≤ saddleValue A R 1 ∧
      saddleValue A R 1 ≤ R * lamMax (adj A p) := by
  have hbd : BddAbove {v | ∃ Y ∈ (Spect R : Set (Matrix ι ι 𝕜)),
      v = (1 : ℝ) * minOver (fun j => hs (A j) Y)} := by
    refine ⟨R * lamMax (adj A p), ?_⟩
    rintro v ⟨Y, hY, rfl⟩
    simpa only [one_mul] using payoff_upper A hA R Y p hY hp
  constructor
  · apply le_csSup hbd
    exact ⟨X, hX, by simp⟩
  · change sSup _ ≤ _
    refine csSup_le ?_ ?_
    · exact ⟨_, X, hX, rfl⟩
    · rintro v ⟨Y, hY, rfl⟩
      simpa only [one_mul] using payoff_upper A hA R Y p hY hp

lemma dall_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (I : Instance 𝕜 n m)
    (hC : I.C.IsHermitian) (hA : ∀ j, (I.A j).IsHermitian) (R g : ℝ) :
    ∀ j, (Dall I R g j).IsHermitian := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (hC.fromBlocks (by simp) isHermitian_zero).sub (isHermitian_one.smul (IsSelfAdjoint.all _))
  · exact (isHermitian_one.smul (IsSelfAdjoint.all _)).sub ((hA j).fromBlocks (by simp) isHermitian_zero)

lemma block_posSemidef {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι 𝕜} {D : Matrix κ κ 𝕜} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks (by simp) hD.isHermitian) fun z => ?_
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum] using
    add_nonneg (hA.dotProduct_mulVec_nonneg (fun i => z (Sum.inl i)))
      (hD.dotProduct_mulVec_nonneg (fun i => z (Sum.inr i)))

noncomputable def primalLift {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜 :=
  Matrix.fromBlocks X 0 0 ((R - RCLike.re X.trace) • (1 : Matrix Unit Unit 𝕜))

lemma primalLift_spect {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕜) (R : ℝ) (hX : X.PosSemidef) (htr : RCLike.re X.trace ≤ R) :
    primalLift X R ∈ (Spect R : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜)) := by
  constructor
  · exact block_posSemidef hX (Matrix.PosSemidef.one.smul (sub_nonneg.mpr htr))
  · simp [primalLift, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, map_sum,
      RCLike.smul_re]


lemma hs_norm_bound {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A X : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hX : X.PosSemidef) :
    hs A X ≤ ‖A‖ * RCLike.re X.trace := by
  have ha : A ≤ algebraMap ℝ (Matrix ι ι 𝕜) ‖A‖ := by
    apply le_algebraMap_of_spectrum_le (R := ℝ) (ha := hA)
    intro μ hμ
    rw [← spectrum.algebraMap_mem_iff 𝕜] at hμ
    have hn := spectrum.norm_le_norm_of_mem hμ
    have hc : ‖(algebraMap ℝ 𝕜 μ)‖ = |μ| := RCLike.norm_ofReal μ
    rw [hc] at hn
    exact (le_abs_self μ).trans hn
  rw [Algebra.algebraMap_eq_smul_one] at ha
  have hp := trace_mul_psd (Matrix.le_iff.mp ha) hX
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, map_sub, RCLike.smul_re] at hp
  simpa only [hs, hA.eq] using (sub_nonneg.mp hp)

lemma opt_bounds {𝕜 : Type*} [RCLike 𝕜] [DecidableEq 𝕜] {n m s : ℕ}
    (I : Instance 𝕜 n m) (R r OPT : ℝ) (hI : I.Normalized s) (hSD : StrongDuality I R r OPT) :
    -R ≤ OPT ∧ OPT ≤ R := by
  have hspos : 1 ≤ s := hI.2.2.2.2.2.2.1
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < s) hI.2.2.2.2.2.2.2.1
  haveI : NeZero n := ⟨ne_of_gt hn⟩
  obtain ⟨X, hX, hval, htr⟩ := hSD.2.2.1
  have htr0 := (RCLike.nonneg_iff.mp hX.1.trace_nonneg).1
  have hu := hs_norm_bound hI.1 hX.1
  have hl := hs_norm_bound hI.1.neg hX.1
  have hc : ‖I.C‖ ≤ 1 := hI.2.2.2.2.1
  have hneg : hs (-I.C) X = -hs I.C X := by simp [hs, Matrix.neg_mul]
  rw [norm_neg, hneg] at hl
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hc htr0]

lemma attainable_of_le_opt {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (I : Instance 𝕜 n m) (R r OPT g : ℝ) (hSD : StrongDuality I R r OPT) (hg : g ≤ OPT) :
    Attainable I R g := by
  obtain ⟨X, hX, hval, htr⟩ := hSD.2.2.1
  exact ⟨X, hX.1, htr, by rwa [hval], hX.2⟩

lemma query_accepts_below {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (I : Instance 𝕜 n m) (R r ξ ζ OPT g cert : ℝ)
    (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (p : Fin (m+1) → ℝ)
    (hC : I.C.IsHermitian) (hA : ∀ j, (I.A j).IsHermitian) (hR : 1 ≤ R) (hr : 1 ≤ r)
    (hb : ∀ j, |I.b j| ≤ R) (hg : |g| ≤ R) (hSD : StrongDuality I R r OPT)
    (hY : Y ∈ Spect R) (hp : p ∈ Simplex (m+1) 1) (hgap : gap (Dall I R g) R 1 Y p ≤ ξ)
    (hc : upCert I R g p - ζ ≤ cert) (hgo : g ≤ OPT) : 0 ≤ cert + ζ := by
  have ht := proposition_2_4 I R r g ξ OPT Y p hC hA hR hr hb hg hSD hY hp hgap
  have hu := (ht.2.1 (attainable_of_le_opt I R r OPT g hSD hgo)).2
  linarith

lemma query_recovery {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (I : Instance 𝕜 n m) (R r ξ ζ OPT g cert : ℝ)
    (Y : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (p : Fin (m+1) → ℝ)
    (hC : I.C.IsHermitian) (hA : ∀ j, (I.A j).IsHermitian) (hR : 1 ≤ R) (hr : 1 ≤ r)
    (hb : ∀ j, |I.b j| ≤ R) (hg : |g| ≤ R) (hSD : StrongDuality I R r OPT)
    (hY : Y ∈ Spect R) (hp : p ∈ Simplex (m+1) 1) (hgap : gap (Dall I R g) R 1 Y p ≤ ξ)
    (hξ : 0 < ξ) (hζ : 0 < ζ) (hc : cert ≤ upCert I R g p) (ha : 0 ≤ cert + ζ) :
    g ≤ OPT + (1+r)*(ξ+ζ) ∧ Y.toBlocks₁₁.PosSemidef ∧
    RCLike.re Y.toBlocks₁₁.trace ≤ R ∧ g-ξ-ζ ≤ hs I.C Y.toBlocks₁₁ ∧
      ∀ j, hs (I.A j) Y.toBlocks₁₁ ≤ I.b j+ξ+ζ := by
  have ht := proposition_2_4 I R r g ξ OPT Y p hC hA hR hr hb hg hSD hY hp hgap
  have hu : -ζ ≤ upCert I R g p := by linarith
  refine ⟨?_, ht.2.2.1 ζ hζ.le hu⟩
  have hrp : 0 < 1+r := by linarith
  by_contra h
  have hgt : OPT+(1+r)*(ξ+ζ) < g := lt_of_not_ge h
  let τ := (g-OPT)/(1+r)
  have hτ : 0 ≤ τ := by
    dsimp [τ]
    apply div_nonneg _ hrp.le
    nlinarith
  have he : OPT+(1+r)*τ = g := by dsimp [τ]; field_simp; ring
  have hs := ht.2.2.2 τ hτ he.le
  have hl := ht.1.1
  have hg' := ht.1.2.2
  have hlarge : ξ+ζ < τ := by
    dsimp [τ]
    apply (lt_div_iff₀ hrp).mpr
    nlinarith
  linarith

end SparseSDP.TwoSided

namespace SparseSDP.TwoSided
abbrev SearchState (σ : Type) := ℝ × ℝ × σ × List (Query σ)

noncomputable def searchStep {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) (_ : ℕ) (st : SearchState σ) : Prog (ForInStep (SearchState σ)) := do
  tick 3
  if st.2.1-st.1 ≤ η then pure (.done (st.1,st.2.1,st.2.2.1,st.2.2.2))
  else
    let g ← op 2 ((st.1+st.2.1)/2)
    let y ← solve g
    let c ← cert g y
    tick 3
    let qs' := st.2.2.2 ++ [⟨g,c,y⟩]
    if 0 ≤ c+ζ then pure (.yield (g,st.2.1,y,qs'))
    else pure (.yield (st.1,g,st.2.2.1,qs'))

noncomputable def searchLoop {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) : ℕ → SearchState σ → Tape → ℕ → ℕ → (SearchState σ × ℕ) × ℕ
  | 0, st, _, cur, cnt => ((st,cur),cnt)
  | k+1, st, tape, cur, cnt =>
    if st.2.1 - st.1 ≤ η then ((st,cur),cnt+3)
    else
      let g := (st.1+st.2.1)/2
      let y := (solve g).exec tape cur (cnt+5)
      let c := (cert g y.1.1).exec tape y.1.2 y.2
      let qs := st.2.2.2 ++ [⟨g,c.1.1,y.1.1⟩]
      let st' := if 0 ≤ c.1.1+ζ then (g,st.2.1,y.1.1,qs) else (st.1,g,st.2.2.1,qs)
      searchLoop solve cert η ζ k st' tape c.1.2 (c.2+3)

lemma exec_bind {α β : Type} (p : Prog α) (f : α → Prog β) (tape : Tape) (cur cnt : ℕ) :
    (p >>= f).exec tape cur cnt =
      let out := p.exec tape cur cnt
      (f out.1.1).exec tape out.1.2 out.2 := rfl

lemma exec_pure {α : Type} (v : α) (tape : Tape) (cur cnt : ℕ) :
    (pure v : Prog α).exec tape cur cnt = ((v,cur),cnt) := rfl

lemma exec_op {α : Type} (k : ℕ) (v : α) (tape : Tape) (cur cnt : ℕ) :
    (op k v).exec tape cur cnt = ((v,cur),cnt+k) := rfl

lemma exec_tick (k : ℕ) (tape : Tape) (cur cnt : ℕ) :
    (tick k).exec tape cur cnt = (((),cur),cnt+k) := rfl

lemma exec_step {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) (x : ℕ) (st : SearchState σ) (tape : Tape) (cur cnt : ℕ) :
    (searchStep solve cert η ζ x st).exec tape cur cnt =
      if st.2.1-st.1 ≤ η then ((.done st,cur),cnt+3)
      else
        let g := (st.1+st.2.1)/2
        let y := (solve g).exec tape cur (cnt+5)
        let c := (cert g y.1.1).exec tape y.1.2 y.2
        let qs := st.2.2.2 ++ [⟨g,c.1.1,y.1.1⟩]
        let st' := if 0 ≤ c.1.1+ζ then (g,st.2.1,y.1.1,qs) else (st.1,g,st.2.2.1,qs)
        ((.yield st',c.1.2),c.2+3) := by
  rcases st with ⟨L,U,keep,qs⟩
  unfold searchStep
  rw [exec_bind, exec_tick]
  dsimp only
  by_cases h : U-L ≤ η
  · rw [if_pos h, if_pos h, exec_pure]
  · rw [if_neg h, if_neg h, exec_bind, exec_op]
    dsimp only
    rw [exec_bind]
    dsimp only
    rw [exec_bind]
    dsimp only
    rw [exec_bind, exec_tick]
    dsimp only
    simp only [Nat.add_assoc, Nat.reduceAdd]
    split <;> rw [exec_pure]

lemma forIn_searchStep {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) (xs : List ℕ) (st : SearchState σ) (tape : Tape) (cur cnt : ℕ) :
    (forIn xs st (searchStep solve cert η ζ)).exec tape cur cnt =
      searchLoop solve cert η ζ xs.length st tape cur cnt := by
  induction xs generalizing st cur cnt with
  | nil => rw [List.forIn_nil]; rfl
  | cons x xs ih =>
    rw [List.forIn_cons, exec_bind, exec_step]
    by_cases h : st.2.1-st.1 ≤ η
    · simp only [h, ↓reduceIte, List.length_cons, searchLoop, exec_pure]
    · simp only [h, ↓reduceIte, List.length_cons, searchLoop]
      exact ih _ _ _
structure SearchGeom {σ : Type} (lo hi ζ : ℝ) (st : SearchState σ) : Prop where
  lower : lo ≤ st.1
  upper : st.2.1 ≤ hi
  ordered : st.1 ≤ st.2.1
  range : ∀ q ∈ st.2.2.2, lo ≤ q.g ∧ q.g ≤ hi
  retained : ∃ q ∈ st.2.2.2, q.g = st.1 ∧ q.sol = st.2.2.1 ∧ (q.g=lo ∨ 0 ≤ q.cert+ζ)

lemma searchLoop_spec {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ lo hi : ℝ) (k : ℕ) (st : SearchState σ) (tape : Tape) (cur cnt : ℕ)
    (hgeom : SearchGeom lo hi ζ st) :
    let out := (searchLoop solve cert η ζ k st tape cur cnt).1.1
    SearchGeom lo hi ζ out ∧ st.2.2.2 ⊆ out.2.2.2 ∧
    out.2.2.2.length ≤ st.2.2.2.length+k ∧
    out.2.1-out.1 ≤ max η ((st.2.1-st.1)/(2:ℝ)^k) ∧
    ∀ opt upper : ℝ, opt ≤ st.2.1 → st.1 ≤ upper →
      (∀ q ∈ out.2.2.2, (q.g ≤ opt → 0 ≤ q.cert+ζ) ∧
        (0 ≤ q.cert+ζ → q.g ≤ upper)) → opt ≤ out.2.1 ∧ out.1 ≤ upper := by
  induction k generalizing st cur cnt with
  | zero =>
    dsimp only [searchLoop]
    refine ⟨hgeom, List.Subset.refl _, by omega, ?_, ?_⟩
    · simpa only [pow_zero, div_one] using le_max_right η (st.2.1-st.1)
    · intro opt upper ho hu hq
      exact ⟨ho,hu⟩
  | succ k ih =>
    dsimp only [searchLoop]
    split
    next hstop =>
      refine ⟨hgeom, List.Subset.refl _, by dsimp only; omega, hstop.trans (le_max_left _ _), ?_⟩
      intro opt upper ho hu hq
      exact ⟨ho,hu⟩
    next hgo =>
      let g := (st.1+st.2.1)/2
      let y := (solve g).exec tape cur (cnt+5)
      let c := (cert g y.1.1).exec tape y.1.2 y.2
      let q : Query σ := ⟨g,c.1.1,y.1.1⟩
      have hgl : st.1 ≤ g := by dsimp [g]; linarith [hgeom.ordered]
      have hgu : g ≤ st.2.1 := by dsimp [g]; linarith [hgeom.ordered]
      have hrange : ∀ z ∈ st.2.2.2 ++ [q], lo ≤ z.g ∧ z.g ≤ hi := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgeom.range z hz
        · have he : z=q := by simpa using hz
          subst z
          exact ⟨hgeom.lower.trans hgl, hgu.trans hgeom.upper⟩
      by_cases ha : 0 ≤ c.1.1+ζ
      · simp only [show 0 ≤ ((cert ((st.1+st.2.1)/2)
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.1).exec tape
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.2
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).2).1.1+ζ from ha, ↓reduceIte]
        have hg' : SearchGeom lo hi ζ (g,st.2.1,y.1.1,st.2.2.2++[q]) :=
          ⟨hgeom.lower.trans hgl,hgeom.upper,hgu,hrange,⟨q,by simp,rfl,rfl,Or.inr ha⟩⟩
        obtain ⟨hgout,hsub,hlen,hw,hsem⟩ := ih (g,st.2.1,y.1.1,st.2.2.2++[q]) c.1.2 (c.2+3) hg'
        refine ⟨hgout, ?_, ?_, ?_, ?_⟩
        · intro z hz
          exact hsub (List.mem_append_left _ hz)
        · simpa only [List.length_append, List.length_singleton, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using hlen
        · convert hw using 1
          congr 1
          dsimp [g]
          rw [pow_succ]
          ring
        · intro opt upper ho hu hq
          have hqa := (hq q (hsub (by simp))).2 ha
          exact hsem opt upper ho hqa hq
      · simp only [show ¬0 ≤ ((cert ((st.1+st.2.1)/2)
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.1).exec tape
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.2
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).2).1.1+ζ from ha, ↓reduceIte]
        have hg' : SearchGeom lo hi ζ (st.1,g,st.2.2.1,st.2.2.2++[q]) := by
          refine ⟨hgeom.lower,hgu.trans hgeom.upper,hgl,hrange,?_⟩
          obtain ⟨z,hz,hzl,hzs,hzc⟩ := hgeom.retained
          exact ⟨z,List.mem_append_left _ hz,hzl,hzs,hzc⟩
        obtain ⟨hgout,hsub,hlen,hw,hsem⟩ := ih (st.1,g,st.2.2.1,st.2.2.2++[q]) c.1.2 (c.2+3) hg'
        refine ⟨hgout, ?_, ?_, ?_, ?_⟩
        · intro z hz
          exact hsub (List.mem_append_left _ hz)
        · simpa only [List.length_append, List.length_singleton, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using hlen
        · convert hw using 1
          congr 1
          dsimp [g]
          rw [pow_succ]
          ring
        · intro opt upper ho hu hq
          have hqa := (hq q (hsub (by simp))).1
          have hopt : opt ≤ g := by
            by_contra h
            exact ha (hqa (le_of_lt (lt_of_not_ge h)))
          exact hsem opt upper hopt hu hq

lemma gappedSearch_exec {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (R η ζ : ℝ) (tape : Tape) (cur cnt : ℕ) :
    (gappedSearch solve cert R η ζ).exec tape cur cnt =
      let K := searchBudget R η
      let y := (solve (-R)).exec tape cur (cnt+6)
      let c := (cert (-R) y.1.1).exec tape y.1.2 y.2
      let out := searchLoop solve cert η ζ (K-1) (-R,R,y.1.1,[⟨-R,c.1.1,y.1.1⟩]) tape c.1.2 c.2
      ((⟨out.1.1.1,out.1.1.2.2.1,out.1.1.2.2.2⟩,out.1.2),out.2) := by
  unfold gappedSearch
  rw [exec_bind, exec_op]
  dsimp only
  rw [exec_bind]
  dsimp only
  rw [exec_bind]
  dsimp only
  rw [exec_bind]
  let yy := (solve (-R)).exec tape cur (cnt+6)
  let cc := (cert (-R) yy.1.1).exec tape yy.1.2 yy.2
  have hh := forIn_searchStep solve cert η ζ (List.range (searchBudget R η-1))
    (-R,R,yy.1.1,[⟨-R,cc.1.1,yy.1.1⟩]) tape cc.1.2 cc.2
  unfold searchStep at hh
  rw [hh]
  rw [List.length_range]
  rfl

lemma searchBudget_width (R η : ℝ) (hR : 0 < R) (hη : 0 < η) :
    2*R/(2:ℝ)^(searchBudget R η-1) ≤ η := by
  have hx : 0 < 2*R/η := by positivity
  have hh := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx).mp
    (Nat.le_ceil (Real.logb 2 (2*R/η)))
  rw [Real.rpow_natCast] at hh
  have he : searchBudget R η-1 = ⌈Real.logb 2 (2*R/η)⌉₊ := by
    unfold searchBudget
    omega
  rw [he]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^⌈Real.logb 2 (2*R/η)⌉₊)).mpr
  have := (div_le_iff₀ hη).mp hh
  nlinarith

end SparseSDP.TwoSided

open SparseSDP.TwoSided in
theorem solution {𝕜 : Type*} [RCLike 𝕜] [DecidableEq 𝕜] {n m s : ℕ} {σ : Type}
    (I : Instance 𝕜 n m)
    (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (Yof : σ → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) (pof : σ → Fin (m + 1) → ℝ)
    (R r η ξ ζ OPT : ℝ) (tape : Tape)
    (hI : I.Normalized s) (hR : 1 ≤ R) (hr : 1 ≤ r) (hb : ∀ j, |I.b j| ≤ R)
    (hSD : StrongDuality I R r OPT) (hη : 0 < η) (hξ : 0 < ξ) (hζ : 0 < ζ)
    (hq : ∀ q ∈ (runVal (gappedSearch solve cert R η ζ) tape).queries,
      Yof q.sol ∈ (Spect R : Set (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜)) ∧
      pof q.sol ∈ Simplex (m + 1) 1 ∧
      gap (Dall I R q.g) R 1 (Yof q.sol) (pof q.sol) ≤ ξ ∧
      upCert I R q.g (pof q.sol) - ζ ≤ q.cert ∧ q.cert ≤ upCert I R q.g (pof q.sol)) :
    (runVal (gappedSearch solve cert R η ζ) tape).queries.length ≤ searchBudget R η ∧
    OPT - η ≤ (runVal (gappedSearch solve cert R η ζ) tape).ghat ∧
    (runVal (gappedSearch solve cert R η ζ) tape).ghat ≤ OPT + (1 + r) * (ξ + ζ) ∧
    (Yof (runVal (gappedSearch solve cert R η ζ) tape).sol).toBlocks₁₁.PosSemidef ∧
    RCLike.re (Matrix.trace (Yof (runVal (gappedSearch solve cert R η ζ) tape).sol).toBlocks₁₁) ≤ R ∧
    OPT - η - ξ - ζ ≤
      hs I.C (Yof (runVal (gappedSearch solve cert R η ζ) tape).sol).toBlocks₁₁ ∧
    ∀ j, hs (I.A j) (Yof (runVal (gappedSearch solve cert R η ζ) tape).sol).toBlocks₁₁ ≤
      I.b j + ξ + ζ  := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hrp : 0 < 1+r := by linarith
  obtain ⟨hOPTlo,hOPThi⟩ := opt_bounds I R r OPT hI hSD
  let K := searchBudget R η
  let y := (solve (-R)).exec tape 0 6
  let c := (cert (-R) y.1.1).exec tape y.1.2 y.2
  let q0 : Query σ := ⟨-R,c.1.1,y.1.1⟩
  let st0 : SearchState σ := (-R,R,y.1.1,[q0])
  let out := (searchLoop solve cert η ζ (K-1) st0 tape c.1.2 c.2).1.1
  have hrun : runVal (gappedSearch solve cert R η ζ) tape =
      (⟨out.1,out.2.2.1,out.2.2.2⟩ : SearchOut σ) := by
    rw [runVal, gappedSearch_exec]
  rw [hrun] at hq ⊢
  have hg0 : SearchGeom (-R) R ζ st0 := by
    refine ⟨le_rfl,le_rfl,by dsimp [st0]; linarith,?_,?_⟩
    · intro q hq
      have he : q=q0 := by simpa [st0] using hq
      subst q
      exact ⟨le_rfl,by dsimp [q0]; linarith⟩
    · exact ⟨q0,by simp [st0],rfl,rfl,Or.inl rfl⟩
  obtain ⟨hgeom,hprefix,hlen,hwidth,hsem⟩ :=
    searchLoop_spec solve cert η ζ (-R) R (K-1) st0 tape c.1.2 c.2 hg0
  change SearchGeom (-R) R ζ out at hgeom
  have hsaf : ∀ q ∈ out.2.2.2,
      (q.g ≤ OPT → 0 ≤ q.cert+ζ) ∧
        (0 ≤ q.cert+ζ → q.g ≤ OPT+(1+r)*(ξ+ζ)) := by
    intro q hqm
    obtain ⟨hY,hp,hgap,hclo,hchi⟩ := hq q hqm
    have hgr : |q.g| ≤ R := abs_le.mpr (hgeom.range q hqm)
    constructor
    · intro hgo
      exact query_accepts_below I R r ξ ζ OPT q.g q.cert (Yof q.sol) (pof q.sol)
        hI.1 hI.2.1 hR hr hb hgr hSD hY hp hgap hclo hgo
    · intro hacc
      exact (query_recovery I R r ξ ζ OPT q.g q.cert (Yof q.sol) (pof q.sol)
        hI.1 hI.2.1 hR hr hb hgr hSD hY hp hgap hξ hζ hchi hacc).1
  have hstart : st0.1 ≤ OPT+(1+r)*(ξ+ζ) := by
    dsimp only [st0]
    nlinarith
  obtain ⟨hoptU,hbound⟩ := hsem OPT (OPT+(1+r)*(ξ+ζ)) hOPThi hstart hsaf
  change OPT ≤ out.2.1 at hoptU
  change out.1 ≤ OPT+(1+r)*(ξ+ζ) at hbound
  have hw : out.2.1-out.1 ≤ η := by
    apply hwidth.trans
    apply max_le le_rfl
    simpa only [st0, sub_neg_eq_add, ← two_mul] using searchBudget_width R η hRpos hη
  have hoptL : OPT-η ≤ out.1 := by linarith
  obtain ⟨q,hqm,hqg,hqs,hqa⟩ := hgeom.retained
  obtain ⟨hY,hp,hgap,hclo,hchi⟩ := hq q hqm
  have hgr : |q.g| ≤ R := abs_le.mpr (hgeom.range q hqm)
  have hacc : 0 ≤ q.cert+ζ := by
    rcases hqa with hqlo | hqa
    · exact (hsaf q hqm).1 (by rw [hqlo]; exact hOPTlo)
    · exact hqa
  have hrec := (query_recovery I R r ξ ζ OPT q.g q.cert (Yof q.sol) (pof q.sol)
    hI.1 hI.2.1 hR hr hb hgr hSD hY hp hgap hξ hζ hchi hacc).2
  rw [hqs,hqg] at hrec
  refine ⟨?_,hoptL,hbound,hrec.1,hrec.2.1,?_,hrec.2.2.2⟩
  · change out.2.2.2.length ≤ K
    change out.2.2.2.length ≤ st0.2.2.2.length+(K-1) at hlen
    have hK : 1 ≤ K := by dsimp [K,searchBudget]; omega
    simpa only [st0,List.length_singleton,Nat.add_sub_of_le hK] using hlen
  · linarith [hrec.2.2.1]


