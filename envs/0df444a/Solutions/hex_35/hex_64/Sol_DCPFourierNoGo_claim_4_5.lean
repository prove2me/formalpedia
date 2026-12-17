-- Prove2me | solution 1 for DCPFourierNoGo.claim_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:41:39.385875+00:00
-- url     : https://prove2.me/submissions/e3515c1e-fdf5-45b8-bf7c-3f6ce3f86351

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3
import Theorems.hex_d9.hex_c7.Thm_DCPFourierNoGo_claim_4_4
import Theorems.hex_60.hex_2e.Thm_TraceNormSeminorm_traceNorm_sum_le
import Theorems.hex_1a.hex_0c.Thm_TraceNormSeminorm_traceNorm_smul
import Theorems.hex_09.hex_61.Thm_TraceNormSeminorm_traceNorm_add_le

open DCPFourierNoGo
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C45

lemma phase_mul_self (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : phase n d h * phase n d h = 1 := by
  unfold phase
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma star_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : star (phase n d h) = phase n d h := by
  unfold phase
  simp [star_pow]

lemma norm_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : ‖phase n d h‖ = 1 := by
  unfold phase
  simp

/-- Squared Euclidean norm of a vector. -/
noncomputable def nsq {E : Type} [Fintype E] (u : E → ℂ) : ℝ := ∑ p, ‖u p‖ ^ 2

lemma nsq_nonneg {E : Type} [Fintype E] (u : E → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg (fun p _ => by positivity)

noncomputable def vnorm {E : Type} [Fintype E] (u : E → ℂ) : ℝ := Real.sqrt (∑ p, ‖u p‖ ^ 2)

lemma star_dot_self' {E : Type} [Fintype E] (u : E → ℂ) :
    star u ⬝ᵥ u = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma vecMulVec_mul_vecMulVec' {E : Type} [Fintype E] (a b c d : E → ℂ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext p q
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma traceNorm_vecMulVec {E : Type} [Fintype E] [DecidableEq E] (u v : E → ℂ) :
    WildeQIT.traceNorm (vecMulVec u (star v)) = vnorm u * vnorm v := by
  unfold WildeQIT.traceNorm vnorm
  set s2 := ∑ p, ‖u p‖ ^ 2 with hs2
  set t2 := ∑ p, ‖v p‖ ^ 2 with ht2
  have hs0 : 0 ≤ s2 := Finset.sum_nonneg (fun p _ => by positivity)
  have ht0 : 0 ≤ t2 := Finset.sum_nonneg (fun p _ => by positivity)
  have hMM : (vecMulVec u (star v))ᴴ * vecMulVec u (star v) = (s2 : ℂ) • vecMulVec v (star v) := by
    rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec', star_dot_self']
  rw [hMM]
  by_cases ht : t2 = 0
  · have hv : v = 0 := by
      funext p
      have h1 : ‖v p‖ ^ 2 = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by positivity)).mp ht.symm.symm p (Finset.mem_univ p)
        exact this
      simpa using h1
    simp [hv, ht]
  · have htpos : 0 < t2 := lt_of_le_of_ne ht0 (Ne.symm ht)
    set B : Matrix E E ℂ := (((Real.sqrt s2 / Real.sqrt t2 : ℝ)) : ℂ) • vecMulVec v (star v) with hB
    have hBpsd : (0 : Matrix E E ℂ) ≤ B := by
      rw [Matrix.nonneg_iff_posSemidef]
      apply Matrix.PosSemidef.smul (posSemidef_vecMulVec_self_star v)
      exact_mod_cast (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hBB : B * B = (s2 : ℂ) • vecMulVec v (star v) := by
      rw [hB, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec', star_dot_self', smul_smul, smul_smul]
      congr 1
      have hst : Real.sqrt t2 ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
      have : (Real.sqrt s2 / Real.sqrt t2) * (t2 * (Real.sqrt s2 / Real.sqrt t2)) = s2 := by
        field_simp
        rw [Real.sq_sqrt hs0, Real.sq_sqrt ht0]
        ring
      rw [← ht2]
      have h2 : (Real.sqrt s2 / Real.sqrt t2) * (Real.sqrt s2 / Real.sqrt t2) * t2 = s2 := by
        calc _ = Real.sqrt s2 / Real.sqrt t2 * (t2 * (Real.sqrt s2 / Real.sqrt t2)) := by ring
          _ = s2 := this
      exact_mod_cast h2
    rw [CFC.sqrt_unique hBB hBpsd, hB, Matrix.trace_smul, trace_vecMulVec, ← dotProduct_comm, star_dot_self']
    -- goal: (↑(√s2/√t2) • ↑t2).re = √s2 * √t2
    simp only [smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hst : Real.sqrt t2 ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    field_simp
    rw [Real.sq_sqrt ht0]


lemma wilde_eq_qalg {E : Type} [Fintype E] [DecidableEq E] (M : Matrix E E ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  unfold WildeQIT.traceNorm QAlgorithms.traceNorm
  have h0 : (0 : Matrix E E ℂ) ≤ Mᴴ * M := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]

lemma tn_sum_le {E σ : Type} [Fintype E] [DecidableEq E] (s : Finset σ) (f : σ → Matrix E E ℂ) :
    WildeQIT.traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, WildeQIT.traceNorm (f k) := by
  simp_rw [wilde_eq_qalg]
  exact TraceNormSeminorm.traceNorm_sum_le s f

lemma tn_add_le {E : Type} [Fintype E] [DecidableEq E] (A B : Matrix E E ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  simp_rw [wilde_eq_qalg]
  exact TraceNormSeminorm.traceNorm_add_le A B

lemma tn_smul {E : Type} [Fintype E] [DecidableEq E] (c : ℂ) (A : Matrix E E ℂ) :
    WildeQIT.traceNorm (c • A) = ‖c‖ * WildeQIT.traceNorm A := by
  simp_rw [wilde_eq_qalg]
  exact TraceNormSeminorm.traceNorm_smul c A


/-- The closed-form vector of the `(y, z)` block of a Step-3 state with summaries `g`. -/
noncomputable def psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    Step3Space r L s n → ℂ :=
  fun p => if p.1 = z ∧ p.2.2.1 = f0 n y p.2.1 ∧ p.2.2.2 = g y p.2.1 ∧ f1 n y p.2.1 = z then
    phase n d (f0 n y p.2.1) else 0

lemma block3_eq {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    (∑ b : Coord L s → Bool, ∑ b' : Coord L s → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single ((z, (b, f0 n y b, g y b)) : Step3Space r L s n)
            (z, (b', f0 n y b', g y b')) (1 : ℂ)
      else 0) = vecMulVec (psi3 g d y z) (star (psi3 g d y z)) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.2.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.2.1]
    · rw [vecMulVec_apply]
      unfold psi3
      simp only [Pi.star_apply]
      by_cases hp : p.1 = z ∧ p.2.2.1 = f0 n y p.2.1 ∧ p.2.2.2 = g y p.2.1 ∧ f1 n y p.2.1 = z
      · by_cases hq : q.1 = z ∧ q.2.2.1 = f0 n y q.2.1 ∧ q.2.2.2 = g y q.2.1 ∧ f1 n y q.2.1 = z
        · rw [if_pos hp, if_pos hq, if_pos ⟨hp.2.2.2, hq.2.2.2⟩, star_phase]
          have e1 : ((z, (p.2.1, f0 n y p.2.1, g y p.2.1)) : Step3Space r L s n) = p := by
            ext <;> simp [hp.1, hp.2.1, hp.2.2.1]
          have e2 : ((z, (q.2.1, f0 n y q.2.1, g y q.2.1)) : Step3Space r L s n) = q := by
            ext <;> simp [hq.1, hq.2.1, hq.2.2.1]
          rw [Matrix.smul_apply, e1, e2, Matrix.single_apply_same, smul_eq_mul, mul_one]
        · rw [if_neg hq]
          simp only [star_zero, mul_zero]
          split_ifs with h1
          · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
            · simp
            · rintro ⟨-, h2⟩
              apply hq
              refine ⟨?_, ?_, ?_, h1.2⟩ <;> rw [← h2]
          · rfl
      · rw [if_neg hp, zero_mul]
        split_ifs with h1
        · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
          · simp
          · rintro ⟨h2, -⟩
            apply hp
            refine ⟨?_, ?_, ?_, h1.1⟩ <;> rw [← h2]
        · rfl
    · intro b' _ hb'
      split_ifs with h1
      · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
        · simp
        · rintro ⟨-, h2⟩
          apply hb'
          rw [← h2]
      · rfl
    · simp
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    split_ifs with h1
    · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
      · simp
      · rintro ⟨h2, -⟩
        apply hb
        rw [← h2]
    · rfl
  · simp

lemma rho3Of_eq {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) :
    rho3Of g d = ((2 : ℂ) ^ (L * s) * ((2 : ℂ) ^ n) ^ (L * s))⁻¹ •
      ∑ y : Coord L s → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        vecMulVec (psi3 g d y z) (star (psi3 g d y z)) := by
  unfold rho3Of
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  exact block3_eq g d y z

lemma nsq_psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    nsq (psi3 g d y z) =
      ((Finset.univ.filter (fun b : Coord L s → Bool => f1 n y b = z)).card : ℝ) := by
  unfold nsq psi3
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
  · rw [Fintype.sum_prod_type, ← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (f0 n y b)]
    · rw [Finset.sum_eq_single (g y b)]
      · by_cases hP : f1 n y b = z
        · simp [hP, norm_phase]
        · simp [hP]
      · intro x _ hx; simp [hx]
      · simp
    · intro h _ hh
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [hh]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun q _ => ?_)
    simp [hx]
  · simp

lemma sum_nsq_psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) :
    ∑ z : ZMod (2 ^ (n - 1)), nsq (psi3 g d y z) = (2 : ℝ) ^ (L * s) := by
  simp_rw [nsq_psi3]
  have := Finset.card_eq_sum_card_fiberwise (f := f1 n y)
    (s := (Finset.univ : Finset (Coord L s → Bool))) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  have h2 : ((2 ^ (L * s) : ℕ) : ℝ) = ∑ z : ZMod (2 ^ (n - 1)),
      (((Finset.univ.filter (fun b : Coord L s → Bool => f1 n y b = z)).card : ℕ) : ℝ) := by
    rw [this]; push_cast; rfl
  push_cast at h2
  exact h2.symm

/-- Outside `BAD`, the exact and reconstructed summaries agree for every control string. -/
lemma summary_eq_of_not_bad {r ℓ L s n : ℕ} (y : Coord L s → ZMod (2 ^ n))
    (hy : y ∉ BAD r ℓ) (b : Coord L s → Bool) :
    exactSummary r y b = reconSummary r ℓ y b := by
  funext i
  have h := hy
  simp only [BAD, Set.mem_setOf_eq, not_exists, not_not] at h
  have h1 := h i (fun t => b (i, t))
  have e1 : exactSummary r y b i =
      exactSummary r y (fun c => if c.1 = i then b (i, c.2) else false) i := by
    simp [exactSummary, blockIP]
  have e2 : reconSummary r ℓ y b i =
      reconSummary r ℓ y (fun c => if c.1 = i then b (i, c.2) else false) i := by
    simp [reconSummary]
  rw [e1, e2]
  exact h1


lemma tn_sub_le {E : Type} [Fintype E] [DecidableEq E] (A B : Matrix E E ℂ) :
    WildeQIT.traceNorm (A - B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  have h := tn_add_le A (-B)
  have h2 := tn_smul (-1 : ℂ) B
  simp only [neg_smul, one_smul, norm_neg, norm_one, one_mul] at h2
  rw [sub_eq_add_neg]
  linarith

lemma tn_rank_one_self {E : Type} [Fintype E] [DecidableEq E] (u : E → ℂ) :
    WildeQIT.traceNorm (vecMulVec u (star u)) = nsq u := by
  rw [traceNorm_vecMulVec]
  unfold vnorm nsq
  exact Real.mul_self_sqrt (Finset.sum_nonneg (fun p _ => by positivity))

end C45

/-- **Claim 4.5** (arXiv:2609.40062v1, p. 10). Under the parameters of Claim 4.4 (`n ≥ 1`,
`m = L·s`, `ℓ ≤ n`, `2^r ≤ n`, `2^s ≤ n^c`), for every secret `d`, Simon's exact Step-3 state
`ρ^{(3)}_d` (Fourier labels discarded) and the state `ρ̂^{(3,ℓ)}_d` obtained by computing the
summaries from the digests `q_1, …, q_m` and then discarding them satisfy
`½‖ρ^{(3)}_d − ρ̂^{(3,ℓ)}_d‖₁ ≤ m n^{c+1} 2^{ℓ−n}`. -/
theorem solution (n L s r ℓ : ℕ) (c : ℝ) (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) (d : ZMod (2 ^ n)) :
    (1 / 2 : ℝ) * WildeQIT.traceNorm
        (rho3 r (L := L) (s := s) d - rho3hat r ℓ (L := L) (s := s) d) ≤
      ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n := by
  classical
  refine le_trans ?_ (DCPFourierNoGo.claim_4_4 n L s r ℓ c hn hℓ hr hs)
  set ge : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r) :=
    fun y b => exactSummary r y b with hge
  set gr : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r) :=
    fun y b => reconSummary r ℓ y b with hgr
  set Bset := Finset.univ.filter (fun y : Coord L s → ZMod (2 ^ n) => y ∈ BAD r ℓ) with hB
  set V : (Coord L s → ZMod (2 ^ n)) → ZMod (2 ^ (n - 1)) →
      Matrix (Step3Space r L s n) (Step3Space r L s n) ℂ := fun y z =>
    vecMulVec (C45.psi3 ge d y z) (star (C45.psi3 ge d y z)) -
      vecMulVec (C45.psi3 gr d y z) (star (C45.psi3 gr d y z)) with hV
  have hdiff : rho3 r (L := L) (s := s) d - rho3hat r ℓ (L := L) (s := s) d =
      ((((2 : ℝ) ^ (L * s) * ((2 : ℝ) ^ n) ^ (L * s))⁻¹ : ℝ) : ℂ) •
        ∑ y ∈ Bset, ∑ z, V y z := by
    unfold rho3 rho3hat
    rw [C45.rho3Of_eq, C45.rho3Of_eq, ← smul_sub, ← Finset.sum_sub_distrib]
    push_cast
    congr 1
    rw [hB, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.sum_sub_distrib]
    split_ifs with hy
    · rfl
    · have hpsi : ∀ z, C45.psi3 ge d y z = C45.psi3 gr d y z := by
        intro z
        funext p
        unfold C45.psi3
        simp only [hge, hgr, C45.summary_eq_of_not_bad y hy]
      have hpsi' : ∀ z, C45.psi3 (fun y b => exactSummary r y b) d y z =
          C45.psi3 (fun y b => reconSummary r ℓ y b) d y z := hpsi
      simp only [hpsi', sub_self, Finset.sum_const_zero]
  have hc0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (L * s) * ((2 : ℝ) ^ n) ^ (L * s))⁻¹ := by positivity
  rw [hdiff, C45.tn_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
  have hbound : WildeQIT.traceNorm (∑ y ∈ Bset, ∑ z, V y z) ≤
      (Bset.card : ℝ) * (2 * (2 : ℝ) ^ (L * s)) := by
    calc WildeQIT.traceNorm (∑ y ∈ Bset, ∑ z, V y z)
        ≤ ∑ y ∈ Bset, WildeQIT.traceNorm (∑ z, V y z) := C45.tn_sum_le _ _
      _ ≤ ∑ y ∈ Bset, ∑ z, WildeQIT.traceNorm (V y z) :=
          Finset.sum_le_sum (fun y _ => C45.tn_sum_le _ _)
      _ ≤ ∑ y ∈ Bset, ∑ z, (C45.nsq (C45.psi3 ge d y z) + C45.nsq (C45.psi3 gr d y z)) := by
          refine Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ => ?_))
          rw [← C45.tn_rank_one_self, ← C45.tn_rank_one_self]
          exact C45.tn_sub_le _ _
      _ = ∑ _y ∈ Bset, (2 * (2 : ℝ) ^ (L * s)) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_add_distrib, C45.sum_nsq_psi3, C45.sum_nsq_psi3]
          ring
      _ = (Bset.card : ℝ) * (2 * (2 : ℝ) ^ (L * s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hbad : badProb r ℓ n L s = (Bset.card : ℝ) / ((2 : ℝ) ^ n) ^ (L * s) := by
    unfold badProb
    rw [hB]
    congr 1
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    push_cast
    rfl
  rw [hbad]
  calc 1 / 2 * (((2 : ℝ) ^ (L * s) * ((2 : ℝ) ^ n) ^ (L * s))⁻¹ *
        WildeQIT.traceNorm (∑ y ∈ Bset, ∑ z, V y z))
      ≤ 1 / 2 * (((2 : ℝ) ^ (L * s) * ((2 : ℝ) ^ n) ^ (L * s))⁻¹ *
          ((Bset.card : ℝ) * (2 * (2 : ℝ) ^ (L * s)))) := by
        gcongr
    _ = (Bset.card : ℝ) / ((2 : ℝ) ^ n) ^ (L * s) := by
        field_simp
