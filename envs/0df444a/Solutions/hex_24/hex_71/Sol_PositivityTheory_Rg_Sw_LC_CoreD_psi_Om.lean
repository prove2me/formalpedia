-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreD.psi_Om
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:06:19.032121+00:00
-- url     : https://prove2.me/submissions/b42293cb-fd9b-4a02-abd7-d88c28352f92

import Definitions.hex_61.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SymKEqZeroOfOm
import Definitions.hex_0f.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SymbolFirstFamilyOfMem
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreD
variable {m n : ℕ} {ε : Fin m → Bool}


lemma pl (p q : Sym m n) (T : Finset ((Fin m × Fin n × Bool) ⊕ (Fin m × Fin n × Bool) →₀ ℕ)) (h : ∀ u, p.coeff u ≠ 0 → q.coeff u ≠ 0 → u ∈ T) :
    psi p q = ∑ u ∈ T, star (p.coeff u) * q.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) := by
  classical
  unfold psi
  have z : ∀ (A B : Finset ((Fin m × Fin n × Bool) ⊕ (Fin m × Fin n × Bool) →₀ ℕ)), (∀ u, p.coeff u ≠ 0 → q.coeff u ≠ 0 → u ∈ B) →
      ∑ u ∈ A, star (p.coeff u) * q.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) =
      ∑ u ∈ A ∩ B, star (p.coeff u) * q.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) := by
    intro A B hB
    refine (Finset.sum_subset Finset.inter_subset_left fun u hu hn => ?_).symm
    by_cases h1 : p.coeff u = 0
    · simp [h1]
    by_cases h2 : q.coeff u = 0
    · simp [h2]
    exact absurd (Finset.mem_inter.mpr ⟨hu, hB u h1 h2⟩) hn
  rw [z _ T h, z T (p.support ∪ q.support) (fun u h1 _ => Finset.mem_union_left _ (MvPolynomial.mem_support_iff.mpr h1)), Finset.inter_comm]

lemma psiSumL {ι : Type*} (p : Sym m n) (F : Finset ι) (f : ι → Sym m n) :
    psi (∑ x ∈ F, f x) p = ∑ x ∈ F, psi (f x) p := by
  have h : ∀ g : Sym m n, psi g p = ∑ u ∈ p.support, star (g.coeff u) * p.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) :=
    fun g => pl g p _ fun u _ h2 => MvPolynomial.mem_support_iff.mpr h2
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_sum, star_sum, Finset.sum_mul, Finset.sum_mul]

lemma psiSumR {ι : Type*} (p : Sym m n) (F : Finset ι) (f : ι → Sym m n) :
    psi p (∑ x ∈ F, f x) = ∑ x ∈ F, psi p (f x) := by
  have h : ∀ g : Sym m n, psi p g = ∑ u ∈ p.support, star (p.coeff u) * g.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ) :=
    fun g => pl p g _ fun u h1 _ => MvPolynomial.mem_support_iff.mpr h1
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_sum, Finset.mul_sum, Finset.sum_mul]

lemma pOm (hadj : ∀ (i j : Fin n) (s t : Sym m n), psi (symK ε i j s) t = psi s (symK ε j i t)) (a b : Sym m n) :
    psi (Om ε a) b = psi a (Om ε b) := by
  rw [Om_apply, Om_apply, psiSumL, psiSumR]
  exact Finset.sum_congr rfl fun ij _ => by rw [hadj, hadj]

lemma pdef (v : Sym m n) (h : psi v v = 0) : v = 0 := by
  rw [pl v v v.support fun u h1 _ => MvPolynomial.mem_support_iff.mpr h1] at h
  have e : ∀ u ∈ v.support, star (v.coeff u) * v.coeff u * ∏ k ∈ u.support, ((u k).factorial : ℂ)
      = ((Complex.normSq (v.coeff u) * ∏ k ∈ u.support, ((u k).factorial : ℝ) : ℝ) : ℂ) := by
    intro u _
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [Finset.sum_congr rfl e, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  have hpos : ∀ u : (Fin m × Fin n × Bool) ⊕ (Fin m × Fin n × Bool) →₀ ℕ, (0:ℝ) < ∏ k ∈ u.support, ((u k).factorial : ℝ) :=
    fun u => Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _
  rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (Complex.normSq_nonneg _) (hpos u).le] at h
  ext u
  rw [MvPolynomial.coeff_zero]
  by_contra hu
  have := h u (MvPolynomial.mem_support_iff.mpr hu)
  exact hu (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (hpos u).ne'))

lemma kr (hadj : ∀ (i j : Fin n) (s t : Sym m n), psi (symK ε i j s) t = psi s (symK ε j i t))
    {N : ℕ} (v : S (n := n) ε N) (h0 : OmS ε N v = 0) (h1 : ∃ u, OmS ε N u = v) : v = 0 := by
  obtain ⟨u, hu⟩ := h1
  have a : Om ε (u : Sym m n) = (v : Sym m n) := congrArg Subtype.val hu
  have b : Om ε (v : Sym m n) = 0 := congrArg Subtype.val h0
  have : psi (v : Sym m n) v = 0 := by
    conv_lhs => arg 1; rw [← a]
    rw [pOm hadj, b]
    simp [psi]
  exact Subtype.ext (pdef _ this)

lemma pk (hadj : ∀ (i j : Fin n) (s t : Sym m n), psi (symK ε i j s) t = psi s (symK ε j i t))
    {N : ℕ} (k : ℕ) (v : S (n := n) ε N) (h : (OmS ε N ^ (k + 1)) v = 0) : OmS ε N v = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    refine kr hadj _ ?_ ⟨(OmS ε N ^ k) v, ?_⟩
    · rw [pow_succ', Module.End.mul_apply] at h; exact h
    · rw [pow_succ', Module.End.mul_apply]

variable (hadj : ∀ (i j : Fin n) (s t : Sym m n), psi (symK ε i j s) t = psi s (symK ε j i t))
include hadj
theorem _root_.solution (a b : Sym m n) : psi (Om ε a) b = psi a (Om ε b)  := by
  exact pOm hadj a b
