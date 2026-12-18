-- Prove2me | solution 1 for CloningCopy.theorem_S3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:56:31.982864+00:00
-- url     : https://prove2.me/submissions/42d5b66a-a2eb-4c27-a24b-ce18c463a4a7

import Mathlib
import Definitions.hex_22.hex_e6.Def_CloningCopy_Cloning
import Theorems.hex_c9.hex_0e.Thm_BenyOreshkov_AQEC_uhlmann
import Theorems.hex_31.hex_03.Thm_FuchsThesis_Fidelity_polar_attainer

noncomputable section

open MixedCloning.Optimal
open scoped Matrix ComplexOrder

open CloningCopy
attribute [local instance] Classical.propDecidable

section Aux
open Matrix
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

lemma s3_cfcSqrt_nonneg (A : Matrix n n ℂ) : 0 ≤ cfc Real.sqrt A :=
  cfc_nonneg (fun x _ => Real.sqrt_nonneg x)

lemma s3_cfcSqrt_eq_sqrt (A : Matrix n n ℂ) (hA : 0 ≤ A) : cfc Real.sqrt A = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc]

lemma s3_cfcSqrt_herm (A : Matrix n n ℂ) : (cfc Real.sqrt A)ᴴ = cfc Real.sqrt A :=
  (IsSelfAdjoint.of_nonneg (s3_cfcSqrt_nonneg A)).star_eq

lemma s3_cfcSqrt_mul_self (A : Matrix n n ℂ) (hA : 0 ≤ A) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  rw [s3_cfcSqrt_eq_sqrt A hA]
  exact CFC.sqrt_mul_sqrt_self A hA

lemma s3_trace_eq_sum (A B : Matrix n n ℂ) :
    (Aᴴ * B).trace = ∑ p : n × n, star (A p.2 p.1) * B p.2 p.1 := by
  rw [Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply, conjTranspose_apply]

lemma s3_trace_re_eq_sum (A : Matrix n n ℂ) :
    (Aᴴ * A).trace.re = ∑ p : n × n, ‖A p.2 p.1‖ ^ 2 := by
  rw [s3_trace_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']
  norm_cast

/-- Cauchy–Schwarz for the Hilbert–Schmidt inner product. -/
lemma s3_norm_trace_sq_le (M N : Matrix n n ℂ) :
    ‖(Mᴴ * N).trace‖ ^ 2 ≤ (Mᴴ * M).trace.re * (Nᴴ * N).trace.re := by
  rw [s3_trace_re_eq_sum, s3_trace_re_eq_sum, s3_trace_eq_sum]
  calc ‖∑ p : n × n, star (M p.2 p.1) * N p.2 p.1‖ ^ 2
      ≤ (∑ p : n × n, ‖M p.2 p.1‖ * ‖N p.2 p.1‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_star]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma s3_rootFidelity_nonneg (X Y : Matrix n n ℂ) : 0 ≤ QAlgorithms.rootFidelity X Y := by
  unfold QAlgorithms.rootFidelity
  have h : (0 : Matrix n n ℂ) ≤ cfc Real.sqrt (cfc Real.sqrt X * Y * cfc Real.sqrt X) :=
    cfc_nonneg (fun x _ => Real.sqrt_nonneg x)
  have ht := (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg
  exact (Complex.nonneg_iff.mp ht).1

lemma s3_trace_herm_mul_im (A B : Matrix n n ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA, hB, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

/-- Affinity dominates the squared fidelity: `F(ρ,σ) ≤ Tr(√ρ √σ)` for states. -/
lemma s3_rootFidelity_sq_le_affinity (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρt : ρ.trace = 1) (hσt : σ.trace = 1) :
    QAlgorithms.rootFidelity ρ σ ^ 2 ≤ (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace.re := by
  have hr0 : 0 ≤ cfc Real.sqrt ρ := s3_cfcSqrt_nonneg ρ
  have hs0 : 0 ≤ cfc Real.sqrt σ := s3_cfcSqrt_nonneg σ
  have hrH := s3_cfcSqrt_herm ρ
  have hsH := s3_cfcSqrt_herm σ
  have hrr := s3_cfcSqrt_mul_self ρ hρ.nonneg
  have hss := s3_cfcSqrt_mul_self σ hσ.nonneg
  have hr4H := s3_cfcSqrt_herm (cfc Real.sqrt ρ)
  have hs4H := s3_cfcSqrt_herm (cfc Real.sqrt σ)
  have hr4 := s3_cfcSqrt_mul_self (cfc Real.sqrt ρ) hr0
  have hs4 := s3_cfcSqrt_mul_self (cfc Real.sqrt σ) hs0
  set r := cfc Real.sqrt ρ with hr
  set s := cfc Real.sqrt σ with hs
  set r4 := cfc Real.sqrt r with hr4d
  set s4 := cfc Real.sqrt s with hs4d
  obtain ⟨U, hU, hUA⟩ := FuchsThesis.Fidelity.polar_attainer (s * r)
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.mp hU)
    rwa [Matrix.star_eq_conjTranspose] at this
  have hAA : (s * r)ᴴ * (s * r) = r * σ * r := by
    rw [conjTranspose_mul, hsH, hrH, ← hss]
    simp only [Matrix.mul_assoc]
  have hrsr0 : 0 ≤ r * σ * r := by
    rw [← hAA]; exact (posSemidef_conjTranspose_mul_self _).nonneg
  have hF : QAlgorithms.rootFidelity ρ σ = (U * (s * r)).trace.re := by
    unfold QAlgorithms.rootFidelity
    rw [hUA, hAA, s3_cfcSqrt_eq_sqrt _ hrsr0]
  -- rewrite the trace through fourth roots
  set Y := r4 * U * s4 with hY
  set Z := s4 * r4 with hZ
  have htr : (U * (s * r)).trace = (Yᴴᴴ * Z).trace := by
    rw [conjTranspose_conjTranspose, hY, hZ, ← hr4, ← hs4]
    calc (U * (s4 * s4 * (r4 * r4))).trace = ((U * s4 * s4 * r4) * r4).trace := by
          simp only [Matrix.mul_assoc]
      _ = (r4 * (U * s4 * s4 * r4)).trace := Matrix.trace_mul_comm _ _
      _ = (r4 * U * s4 * (s4 * r4)).trace := by simp only [Matrix.mul_assoc]
  have hCS := s3_norm_trace_sq_le Yᴴ Z
  rw [← htr, conjTranspose_conjTranspose] at hCS
  -- the `Z` factor is the affinity
  have hZZ : (Zᴴ * Z).trace.re = (r * s).trace.re := by
    rw [hZ, conjTranspose_mul, hs4H, hr4H]
    rw [show r4 * s4 * (s4 * r4) = r4 * ((s4 * s4) * r4) by simp only [Matrix.mul_assoc], hs4,
      Matrix.trace_mul_comm, Matrix.mul_assoc, hr4, Matrix.trace_mul_comm]
  -- the `Y` factor is at most one
  have hYY : (Y * Yᴴ).trace.re ≤ 1 := by
    have h1 : (Y * Yᴴ).trace = ((U * s * Uᴴ)ᴴ * r).trace := by
      have e1 : Y * Yᴴ = r4 * (U * s4 * s4 * Uᴴ * r4) := by
        rw [hY, conjTranspose_mul, conjTranspose_mul, hs4H, hr4H]
        simp only [Matrix.mul_assoc]
      have e2 : (U * s * Uᴴ)ᴴ * r = (U * s4 * s4 * Uᴴ * r4) * r4 := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hsH, ← hr4, ← hs4]
        simp only [Matrix.mul_assoc]
      rw [e1, e2, Matrix.trace_mul_comm]
    have h2 := s3_norm_trace_sq_le (U * s * Uᴴ) r
    have h3 : ((U * s * Uᴴ)ᴴ * (U * s * Uᴴ)).trace.re = 1 := by
      have e3 : (U * s * Uᴴ)ᴴ * (U * s * Uᴴ) = U * σ * Uᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hsH, ← hss]
        calc U * (s * Uᴴ) * (U * s * Uᴴ) = U * s * (Uᴴ * U) * s * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * (s * s) * Uᴴ := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [e3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hσt]
      simp
    have h4 : (rᴴ * r).trace.re = 1 := by rw [hrH, hrr, hρt]; simp
    rw [h3, h4, one_mul] at h2
    rw [h1]
    have h5 : ‖((U * s * Uᴴ)ᴴ * r).trace‖ ≤ 1 := by
      rcases le_or_gt ‖((U * s * Uᴴ)ᴴ * r).trace‖ 1 with hle | hgt
      · exact hle
      · nlinarith [norm_nonneg ((U * s * Uᴴ)ᴴ * r).trace]
    exact (Complex.re_le_norm _).trans h5
  have hZ0 : 0 ≤ (Zᴴ * Z).trace.re :=
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Z).trace_nonneg).1
  have hF0 := s3_rootFidelity_nonneg ρ σ
  rw [hF] at hF0 ⊢
  have hre : (U * (s * r)).trace.re ≤ ‖(U * (s * r)).trace‖ := Complex.re_le_norm _
  calc (U * (s * r)).trace.re ^ 2 ≤ ‖(U * (s * r)).trace‖ ^ 2 := by gcongr
    _ ≤ (Y * Yᴴ).trace.re * (Zᴴ * Z).trace.re := hCS
    _ ≤ 1 * (Zᴴ * Z).trace.re := by gcongr
    _ = (r * s).trace.re := by rw [one_mul, hZZ]

lemma s3_trace_mul_nonneg (M Y : Matrix n n ℂ) (hM : M.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (M * Y).trace.re := by
  have hSsa : IsSelfAdjoint (CFC.sqrt M) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)
  have hSh : (CFC.sqrt M)ᴴ = CFC.sqrt M := hSsa.star_eq
  have hSS : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have htr : (M * Y).trace = (CFC.sqrt M * Y * (CFC.sqrt M)ᴴ).trace := by
    rw [hSh]
    conv_lhs => rw [← hSS]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hpsd : (CFC.sqrt M * Y * (CFC.sqrt M)ᴴ).PosSemidef := hY.mul_mul_conjTranspose_same _
  rw [htr]
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

end Aux

section Channel
open Matrix
open scoped MatrixOrder Kronecker

variable {d N : ℕ} {X : Type} [Fintype X]

/-- `K_x = √E_x`. -/
def s3K (E : X → Op (Word (Fin d) N)) (x : X) : Op (Word (Fin d) N) := cfc Real.sqrt (E x)

/-- `√ρ̂_x`. -/
def s3S (est : X → Op (Fin d)) (x : X) : Op (Fin d) := cfc Real.sqrt (est x)

/-- The coherent measurement isometry `W = Σ_x |x⟩ ⊗ K_x`. -/
def s3W (E : X → Op (Word (Fin d) N)) : Matrix (X × Word (Fin d) N) (Word (Fin d) N) ℂ :=
  Matrix.of fun p h => s3K E p.1 p.2 h

/-- Coherent measurement followed by the controlled preparation of `|Ψ_{ρ̂_x}⟩`. -/
def s3Z (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) :
    Matrix ((X × Word (Fin d) N) × (Fin d × Fin d)) (Word (Fin d) N) ℂ :=
  Matrix.of fun q h => s3K E q.1.1 q.1.2 h * s3S est q.1.1 q.2.1 q.2.2

/-- The uncomputed map `G = (W† ⊗ I) Z = Σ_x E_x ⊗ |Ψ_{ρ̂_x}⟩`. -/
def s3G (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) :
    Matrix (Word (Fin d) N × (Fin d × Fin d)) (Word (Fin d) N) ℂ :=
  Matrix.of fun q h => ∑ x, E x q.1 h * s3S est x q.2.1 q.2.2

/-- The branch orthogonal to the range of `W`, `Q = ((I − W W†) ⊗ I) Z`. -/
def s3Q (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) :
    Matrix ((X × Word (Fin d) N) × (Fin d × Fin d)) (Word (Fin d) N) ℂ :=
  ((1 - s3W E * (s3W E)ᴴ) ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) * s3Z E est

lemma s3K_sq (E : X → Op (Word (Fin d) N)) (hE : ∀ x, (E x).PosSemidef) (x : X) :
    (s3K E x)ᴴ * s3K E x = E x := by
  unfold s3K
  rw [s3_cfcSqrt_herm, s3_cfcSqrt_mul_self _ (hE x).nonneg]

lemma s3S_sq (est : X → Op (Fin d)) (hest : ∀ x, IsState (est x)) (x : X) :
    (s3S est x)ᴴ * s3S est x = est x := by
  unfold s3S
  rw [s3_cfcSqrt_herm, s3_cfcSqrt_mul_self _ (hest x).1.nonneg]

lemma s3W_iso (E : X → Op (Word (Fin d) N)) (hE : ∀ x, (E x).PosSemidef) (hsum : ∑ x, E x = 1) :
    (s3W E)ᴴ * s3W E = 1 := by
  rw [← hsum]
  ext h1 h2
  rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← s3K_sq E hE x, Matrix.mul_apply]
  simp [s3W, conjTranspose_apply]

lemma s3_sum_sq_eq_trace (S : Op (Fin d)) :
    ∑ p : Fin d × Fin d, star (S p.1 p.2) * S p.1 p.2 = (Sᴴ * S).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, conjTranspose_apply]

lemma s3Z_iso (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d))
    (hA : IsTomographyAlgorithm E est) : (s3Z E est)ᴴ * s3Z E est = 1 := by
  obtain ⟨hE, hsum, hest⟩ := hA
  rw [← s3W_iso E hE hsum]
  ext h1 h2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1' : ∀ q : Fin d × Fin d,
      (s3Z E est)ᴴ h1 (p, q) * s3Z E est (p, q) h2 =
        (star (s3K E p.1 p.2 h1) * s3K E p.1 p.2 h2) *
          (star (s3S est p.1 q.1 q.2) * s3S est p.1 q.1 q.2) := by
    intro q
    simp only [conjTranspose_apply, s3Z, Matrix.of_apply, star_mul']
    ring
  simp only [h1']
  rw [← Finset.mul_sum, s3_sum_sq_eq_trace, s3S_sq est hest, (hest p.1).2, mul_one]
  simp [s3W, conjTranspose_apply]

lemma s3G_eq (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) (hE : ∀ x, (E x).PosSemidef) :
    s3G E est = ((s3W E)ᴴ ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) * s3Z E est := by
  ext q h
  obtain ⟨h0, a, a'⟩ := q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hin : ∀ (p : X × Word (Fin d) N) (b : Fin d × Fin d),
      ((s3W E)ᴴ ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) (h0, (a, a')) (p, b) *
        s3Z E est (p, b) h =
      if (a, a') = b then star (s3K E p.1 p.2 h0) * (s3K E p.1 p.2 h * s3S est p.1 a a') else 0 := by
    intro p b
    rw [kronecker_apply, Matrix.one_apply]
    split_ifs with hb
    · subst hb
      simp [s3W, s3Z, conjTranspose_apply]
    · simp
  simp only [hin, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  simp only [s3G, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← s3K_sq E hE x, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h'' _ => ?_
  simp only [conjTranspose_apply]
  ring

lemma s3_tp_core (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d))
    (hA : IsTomographyAlgorithm E est) :
    (s3G E est)ᴴ * s3G E est + (s3Q E est)ᴴ * s3Q E est = 1 := by
  have hW := s3W_iso E hA.1 hA.2.1
  have hZ := s3Z_iso E est hA
  set W := s3W E
  set Z := s3Z E est
  set P : Matrix (X × Word (Fin d) N) (X × Word (Fin d) N) ℂ := 1 - W * Wᴴ with hP
  have hPH : Pᴴ = P := by
    rw [hP, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : Pᴴ * P = P := by
    rw [hPH, hP]
    calc (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ - W * Wᴴ + W * (Wᴴ * W) * Wᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - W * Wᴴ := by rw [hW, Matrix.mul_one]; abel
  rw [s3G_eq E est hA.1]
  unfold s3Q
  rw [← hP]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_one]
  calc Zᴴ * (W ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
        ((Wᴴ ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) * Z) +
        Zᴴ * (Pᴴ ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
        ((P ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) * Z)
      = Zᴴ * (((W * Wᴴ) ⊗ₖ ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) * 1)) +
          ((Pᴴ * P) ⊗ₖ ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) * 1))) * Z := by
        rw [mul_kronecker_mul, mul_kronecker_mul]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Zᴴ * Z := by
        rw [hPP, Matrix.mul_one, ← add_kronecker, hP, add_sub_cancel, one_kronecker_one,
          Matrix.mul_one]
    _ = 1 := hZ

/-- The Kraus operators of the cloning map: the uncomputed branch (with the purifying register
traced out) and the orthogonal branch, written on `N + 1` registers (new copy last). -/
def s3Kraus (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) :
    (Fin d ⊕ ((X × Word (Fin d) N) × (Fin d × Fin d))) →
      Matrix (Word (Fin d) (N + 1)) (Word (Fin d) N) ℂ
  | Sum.inl a' => Matrix.of fun w h => s3G E est (Fin.init w, (w (Fin.last N), a')) h
  | Sum.inr r => Matrix.of fun w h =>
      if w = Fin.snoc (α := fun _ => Fin d) r.1.2 r.2.1 then s3Q E est r h else 0

lemma s3Kraus_inl (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) (a' : Fin d)
    (w : Word (Fin d) (N + 1)) (h : Word (Fin d) N) :
    s3Kraus E est (Sum.inl a') w h = s3G E est (Fin.init w, (w (Fin.last N), a')) h := rfl

lemma s3Kraus_inr (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d))
    (r : (X × Word (Fin d) N) × (Fin d × Fin d)) (w : Word (Fin d) (N + 1)) (h : Word (Fin d) N) :
    s3Kraus E est (Sum.inr r) w h =
      if w = Fin.snoc (α := fun _ => Fin d) r.1.2 r.2.1 then s3Q E est r h else 0 := rfl

/-- Summing over `N + 1` registers as `N` registers and a last one. -/
lemma s3_sum_word {M : Type*} [AddCommMonoid M] (f : Word (Fin d) (N + 1) → M) :
    ∑ w, f w = ∑ p : Word (Fin d) N × Fin d, f (Fin.snoc (α := fun _ => Fin d) p.1 p.2) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (N + 1) => Fin d)).sum_comp, ← (Equiv.prodComm _ _).sum_comp]
  rfl

lemma s3Kraus_tp (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d))
    (hA : IsTomographyAlgorithm E est) :
    ∑ k, (s3Kraus E est k)ᴴ * s3Kraus E est k = 1 := by
  rw [Fintype.sum_sum_type, ← s3_tp_core E est hA]
  congr 1
  · ext h1 h2
    rw [Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, s3Kraus_inl]
    simp only [s3_sum_word, Fin.init_snoc, Fin.snoc_last]
    rw [← Fintype.sum_prod_type']
    let e2 : Fin d × (Word (Fin d) N × Fin d) ≃ Word (Fin d) N × (Fin d × Fin d) :=
      { toFun := fun q => (q.2.1, (q.2.2, q.1))
        invFun := fun j => (j.2.2, (j.1, j.2.1))
        left_inv := fun q => rfl
        right_inv := fun j => rfl }
    exact e2.sum_comp (fun j => star (s3G E est j h1) * s3G E est j h2)
  · ext h1 h2
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.snoc (α := fun _ => Fin d) r.1.2 r.2.1)]
    · simp [conjTranspose_apply, s3Kraus_inr]
    · intro w hw
      simp [conjTranspose_apply, s3Kraus_inr, hw]

end Channel

section Fid
open Matrix
open scoped MatrixOrder Kronecker

variable {d N : ℕ} {X : Type} [Fintype X]

/-- The cloning map `T(A) = Σ_k K_k A K_k†`. -/
def s3T (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) : Cloner d N (N + 1) :=
  fun A => ∑ k, s3Kraus E est k * A * (s3Kraus E est k)ᴴ

lemma s3T_isChannel (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d))
    (hA : IsTomographyAlgorithm E est) : QAlgorithms.IsChannel (s3T E est) := by
  let e := Fintype.equivFin (Fin d ⊕ ((X × Word (Fin d) N) × (Fin d × Fin d)))
  refine ⟨_, fun j => s3Kraus E est (e.symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [e.symm.sum_comp (fun k => (s3Kraus E est k)ᴴ * s3Kraus E est k)]
    exact s3Kraus_tp E est hA
  · intro A
    unfold QAlgorithms.krausApply s3T
    exact (e.symm.sum_comp (fun k => s3Kraus E est k * A * (s3Kraus E est k)ᴴ)).symm

omit [Fintype X] in
lemma s3_tensorPower_snoc {α : Type} (A : Op α) (h h' : Word α N) (a b : α) :
    tensorPower (N + 1) A (Fin.snoc (α := fun _ => α) h a) (Fin.snoc (α := fun _ => α) h' b) =
      tensorPower N A h h' * A a b := by
  change (∏ t, A (Fin.snoc (α := fun _ => α) h a t) (Fin.snoc (α := fun _ => α) h' b t)) =
    (∏ t, A (h t) (h' t)) * A a b
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype X] in
lemma s3_tensorPower_mul {α : Type} [Fintype α] (n : ℕ) (A B : Op α) :
    tensorPower n A * tensorPower n B = tensorPower n (A * B) := by
  ext i j
  simp only [tensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

omit [Fintype X] in
lemma s3_tensorPower_conjTranspose {α : Type} (n : ℕ) (A : Op α) :
    (tensorPower n A)ᴴ = tensorPower n Aᴴ := by
  ext i j
  simp [tensorPower, conjTranspose_apply]

omit [Fintype X] in
lemma s3_tensorPower_sqrt (n : ℕ) (ρ : Op (Fin d)) (hρ : ρ.PosSemidef) :
    tensorPower n (cfc Real.sqrt ρ) * (tensorPower n (cfc Real.sqrt ρ))ᴴ = tensorPower n ρ := by
  rw [s3_tensorPower_conjTranspose, s3_tensorPower_mul, s3_cfcSqrt_herm,
    s3_cfcSqrt_mul_self _ hρ.nonneg]

omit [Fintype X] in
lemma s3_trace_conj_mul {m : Type} [Fintype m] (A B : Matrix m m ℂ) :
    (Aᴴ * B).trace = ∑ i, ∑ j, star (A i j) * B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]

omit [Fintype X] in
lemma s3_contraction {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (C : Matrix α β ℂ) (hC : C * Cᴴ = 1) : Cᴴ * C ≤ 1 := by
  rw [Matrix.le_iff]
  have h : 1 - Cᴴ * C = (1 - Cᴴ * C)ᴴ * (1 - Cᴴ * C) := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    rw [show Cᴴ * C * (Cᴴ * C) = Cᴴ * (C * Cᴴ) * C by simp only [Matrix.mul_assoc], hC,
      Matrix.mul_one]
    abel
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- The contraction identifying the main Kraus index and an input word with an output word. -/
def s3C (d N : ℕ) (X : Type) :
    Matrix (Word (Fin d) (N + 1))
      ((Fin d ⊕ ((X × Word (Fin d) N) × (Fin d × Fin d))) × Word (Fin d) N) ℂ :=
  Matrix.of fun y q => if q.1 = Sum.inl (y (Fin.last N)) ∧ q.2 = Fin.init y then 1 else 0

lemma s3C_co (d N : ℕ) (X : Type) [Fintype X] : s3C d N X * (s3C d N X)ᴴ = 1 := by
  ext y y'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Sum.inl (y (Fin.last N)), Fin.init y)]
  · simp only [s3C, Matrix.of_apply, conjTranspose_apply, and_self, if_true, one_mul,
      Matrix.one_apply]
    by_cases hyy : y = y'
    · subst hyy; simp
    · rw [if_neg hyy]
      have : ¬ (Sum.inl (y (Fin.last N)) = (Sum.inl (y' (Fin.last N)) :
          Fin d ⊕ ((X × Word (Fin d) N) × (Fin d × Fin d))) ∧ Fin.init y = Fin.init y') := by
        rintro ⟨h1, h2⟩
        apply hyy
        rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self y', h2, Sum.inl_injective h1]
      rw [if_neg this]
      simp
  · intro q hq
    simp only [s3C, Matrix.of_apply]
    rw [if_neg]
    · simp
    · rintro ⟨h1, h2⟩
      exact hq (Prod.ext h1 h2)


omit [Fintype X] in
lemma s3_tensorPower_trace {α : Type} [Fintype α] (m : ℕ) (A : Op α) :
    (tensorPower m A).trace = A.trace ^ m := by
  rw [← Fin.prod_const]
  simp only [Matrix.trace, Matrix.diag, tensorPower]
  rw [Fintype.prod_sum]

lemma s3_overlap (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) (r : Op (Fin d)) :
    ∑ w, ∑ y, ∑ q, star (tensorPower (N + 1) r w y) * s3C d N X y q *
        (s3Kraus E est q.1 * tensorPower N r) w q.2 =
      ∑ x, ((tensorPower N r)ᴴ * (E x * tensorPower N r)).trace * (rᴴ * s3S est x).trace := by
  have h1 : ∀ w y, ∑ q, star (tensorPower (N + 1) r w y) * s3C d N X y q *
      (s3Kraus E est q.1 * tensorPower N r) w q.2 =
      star (tensorPower (N + 1) r w y) *
        (s3Kraus E est (Sum.inl (y (Fin.last N))) * tensorPower N r) w (Fin.init y) := by
    intro w y
    rw [Fintype.sum_eq_single (Sum.inl (y (Fin.last N)), Fin.init y)]
    · simp [s3C]
    · intro q hq
      simp only [s3C, Matrix.of_apply]
      rw [if_neg (fun h => hq (Prod.ext h.1 h.2))]
      simp
  simp only [h1]
  simp only [s3_sum_word (fun w => ∑ y, star (tensorPower (N + 1) r w y) *
    (s3Kraus E est (Sum.inl (y (Fin.last N))) * tensorPower N r) w (Fin.init y))]
  simp only [s3_sum_word (fun y => star (tensorPower (N + 1) r _ y) *
    (s3Kraus E est (Sum.inl (y (Fin.last N))) * tensorPower N r) _ (Fin.init y))]
  simp only [Fin.init_snoc, Fin.snoc_last, s3_tensorPower_snoc]
  have h2 : ∀ (p1 p2 : Word (Fin d) N × Fin d),
      (s3Kraus E est (Sum.inl p2.2) * tensorPower N r) (Fin.snoc (α := fun _ => Fin d) p1.1 p1.2)
          p2.1 =
        (∑ x, (E x * tensorPower N r) ⊗ₖ s3S est x) p1 p2 := by
    intro p1 p2
    rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [s3Kraus_inl, Fin.init_snoc, Fin.snoc_last, s3G, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun h' _ => ?_
    ring
  simp only [h2]
  have h4 : ∀ (M : Matrix (Word (Fin d) N × Fin d) (Word (Fin d) N × Fin d) ℂ),
      ∑ p1 : Word (Fin d) N × Fin d, ∑ p2 : Word (Fin d) N × Fin d,
        star (tensorPower N r p1.1 p2.1 * r p1.2 p2.2) * M p1 p2 =
      ((tensorPower N r ⊗ₖ r)ᴴ * M).trace := by
    intro M
    rw [s3_trace_conj_mul]
    rfl
  refine Eq.trans (h4 _) ?_
  rw [conjTranspose_kronecker, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, trace_kronecker]

end Fid

theorem solution (c' : ℝ) (hc' : 0 ≤ c') (d N : ℕ) (S : Set (Op (Fin d)))
    (hS : ∀ ρ ∈ S, IsState ρ) (X : Type) [Fintype X]
    (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) (hA : IsTomographyAlgorithm E est)
    (ε : ℝ) (hε : 0 ≤ ε) (hfail : ∀ ρ ∈ S, failureProb E est ε ρ ≤ c' * ε) :
    ∃ T : Cloner d N (N + 1), QAlgorithms.IsChannel T ∧
      ∀ ρ ∈ S, 1 - 2 * (c' + 1) * ε ≤
        fidelity (tensorPower (N + 1) ρ) (T (tensorPower N ρ)) := by
  refine ⟨s3T E est, s3T_isChannel E est hA, ?_⟩
  intro ρ hρS
  have hρ := hS ρ hρS
  have hψ : WildeQIT.partialTraceRight (Matrix.vecMulVec
      (fun p : Word (Fin d) (N + 1) × Word (Fin d) (N + 1) =>
        tensorPower (N + 1) (cfc Real.sqrt ρ) p.1 p.2)
      (star (fun p : Word (Fin d) (N + 1) × Word (Fin d) (N + 1) =>
        tensorPower (N + 1) (cfc Real.sqrt ρ) p.1 p.2))) = tensorPower (N + 1) ρ := by
    ext i j
    rw [← s3_tensorPower_sqrt (N + 1) ρ hρ.1, Matrix.mul_apply]
    simp [WildeQIT.partialTraceRight, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
  have hφ : WildeQIT.partialTraceRight (Matrix.vecMulVec
      (fun p : Word (Fin d) (N + 1) ×
          ((Fin d ⊕ ((X × Word (Fin d) N) × (Fin d × Fin d))) × Word (Fin d) N) =>
        (s3Kraus E est p.2.1 * tensorPower N (cfc Real.sqrt ρ)) p.1 p.2.2)
      (star (fun p : Word (Fin d) (N + 1) ×
          ((Fin d ⊕ ((X × Word (Fin d) N) × (Fin d × Fin d))) × Word (Fin d) N) =>
        (s3Kraus E est p.2.1 * tensorPower N (cfc Real.sqrt ρ)) p.1 p.2.2))) =
      s3T E est (tensorPower N ρ) := by
    ext i j
    unfold s3T
    rw [Matrix.sum_apply]
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← s3_tensorPower_sqrt N ρ hρ.1]
    rw [show s3Kraus E est k * (tensorPower N (cfc Real.sqrt ρ) *
          (tensorPower N (cfc Real.sqrt ρ))ᴴ) * (s3Kraus E est k)ᴴ =
        (s3Kraus E est k * tensorPower N (cfc Real.sqrt ρ)) *
          (s3Kraus E est k * tensorPower N (cfc Real.sqrt ρ))ᴴ by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  have hU := (BenyOreshkov.AQEC.uhlmann
      (fun p : Word (Fin d) (N + 1) × Word (Fin d) (N + 1) =>
        tensorPower (N + 1) (cfc Real.sqrt ρ) p.1 p.2)
      (fun p : Word (Fin d) (N + 1) ×
          ((Fin d ⊕ ((X × Word (Fin d) N) × (Fin d × Fin d))) × Word (Fin d) N) =>
        (s3Kraus E est p.2.1 * tensorPower N (cfc Real.sqrt ρ)) p.1 p.2.2)).2
  have hmem := hU ⟨s3C d N X, s3_contraction _ (s3C_co d N X), rfl⟩
  rw [hψ, hφ, s3_overlap E est (cfc Real.sqrt ρ)] at hmem
  have hr0 : (cfc Real.sqrt ρ)ᴴ = cfc Real.sqrt ρ := s3_cfcSqrt_herm ρ
  have hω : ∀ x, ((tensorPower N (cfc Real.sqrt ρ))ᴴ *
      (E x * tensorPower N (cfc Real.sqrt ρ))).trace = (E x * tensorPower N ρ).trace := by
    intro x
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, s3_tensorPower_sqrt N ρ hρ.1]
  have hreal : ∀ x, ((cfc Real.sqrt ρ)ᴴ * s3S est x).trace.im = 0 := by
    intro x
    rw [hr0]
    exact s3_trace_herm_mul_im _ _ (s3_cfcSqrt_herm ρ) (s3_cfcSqrt_herm (est x))
  simp only [hω] at hmem
  have hre : (∑ x, (E x * tensorPower N ρ).trace * ((cfc Real.sqrt ρ)ᴴ * s3S est x).trace).re =
      ∑ x, (E x * tensorPower N ρ).trace.re * ((cfc Real.sqrt ρ) * s3S est x).trace.re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_re, hreal x, mul_zero, sub_zero, hr0]
  have hRlb : ∑ x, (E x * tensorPower N ρ).trace.re * ((cfc Real.sqrt ρ) * s3S est x).trace.re ≤
      QAlgorithms.rootFidelity (tensorPower (N + 1) ρ) (s3T E est (tensorPower N ρ)) := by
    rw [← hre]
    exact (Complex.re_le_norm _).trans hmem
  have hω_psd : (tensorPower N ρ).PosSemidef := by
    rw [← s3_tensorPower_sqrt N ρ hρ.1]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hp0 : ∀ x, 0 ≤ (E x * tensorPower N ρ).trace.re :=
    fun x => s3_trace_mul_nonneg _ _ (hA.1 x) hω_psd
  have hpsum : ∑ x, (E x * tensorPower N ρ).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hA.2.1, Matrix.one_mul,
      s3_tensorPower_trace, hρ.2, one_pow, Complex.one_re]
  have haff : ∀ x, fidelity ρ (est x) ≤ ((cfc Real.sqrt ρ) * s3S est x).trace.re := by
    intro x
    unfold fidelity s3S
    exact s3_rootFidelity_sq_le_affinity ρ (est x) hρ.1 (hA.2.2 x).1 hρ.2 (hA.2.2 x).2
  have hF0 : ∀ x, 0 ≤ fidelity ρ (est x) := fun x => by unfold fidelity; positivity
  have hfp := hfail ρ hρS
  unfold failureProb at hfp
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x => fidelity ρ (est x) < 1 - ε)
    (fun x => (E x * tensorPower N ρ).trace.re * fidelity ρ (est x))
  have hsplitp := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x => fidelity ρ (est x) < 1 - ε) (fun x => (E x * tensorPower N ρ).trace.re)
  have hbad0 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => fidelity ρ (est x) < 1 - ε),
      (E x * tensorPower N ρ).trace.re * fidelity ρ (est x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (hF0 x)
  have hfp0 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => fidelity ρ (est x) < 1 - ε),
      (E x * tensorPower N ρ).trace.re :=
    Finset.sum_nonneg fun x _ => hp0 x
  have hgood : (1 - ε) * ∑ x ∈ Finset.univ.filter (fun x => ¬ fidelity ρ (est x) < 1 - ε),
      (E x * tensorPower N ρ).trace.re ≤
      ∑ x ∈ Finset.univ.filter (fun x => ¬ fidelity ρ (est x) < 1 - ε),
      (E x * tensorPower N ρ).trace.re * fidelity ρ (est x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' : 1 - ε ≤ fidelity ρ (est x) := not_lt.mp (Finset.mem_filter.mp hx).2
    nlinarith [hp0 x]
  have hpa : ∑ x, (E x * tensorPower N ρ).trace.re * fidelity ρ (est x) ≤
      ∑ x, (E x * tensorPower N ρ).trace.re * ((cfc Real.sqrt ρ) * s3S est x).trace.re :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (haff x) (hp0 x)
  set fp := ∑ x ∈ Finset.univ.filter (fun x => fidelity ρ (est x) < 1 - ε),
      (E x * tensorPower N ρ).trace.re with hfpdef
  set R := QAlgorithms.rootFidelity (tensorPower (N + 1) ρ) (s3T E est (tensorPower N ρ)) with hR
  have hgoodsum : ∑ x ∈ Finset.univ.filter (fun x => ¬ fidelity ρ (est x) < 1 - ε),
      (E x * tensorPower N ρ).trace.re = 1 - fp := by linarith
  rw [hgoodsum] at hgood
  have hRge : 1 - (c' + 1) * ε ≤ R := by nlinarith
  have hR0 : 0 ≤ R := s3_rootFidelity_nonneg _ _
  show 1 - 2 * (c' + 1) * ε ≤ R ^ 2
  nlinarith [sq_nonneg (R - 1)]
