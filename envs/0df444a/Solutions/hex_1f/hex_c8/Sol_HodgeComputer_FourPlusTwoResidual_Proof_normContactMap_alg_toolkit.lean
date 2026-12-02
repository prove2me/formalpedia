-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_alg_toolkit
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:01:08.789747+00:00
-- url     : https://prove2.me/submissions/9bf1de38-986b-4b8f-89a8-01f524a85788

import Definitions.hex_23.hex_b6.Def_HodgeComputerFPT_NormContactMap_CyclicRing

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

section AlgToolkitProof

theorem mvPolynomial_chain_rule {R : Type*} [CommRing R] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin m) R) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g P) =
      ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i P) * MvPolynomial.pderiv j (g i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k ih =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, ih,
      MvPolynomial.pderiv_X, Pi.single_apply, map_add]
    rw [Finset.mul_sum]
    have hsingle : ∑ i : Fin m, (MvPolynomial.aeval g p *
        MvPolynomial.aeval g (if i = k then (1 : MvPolynomial (Fin m) R) else 0)) *
        MvPolynomial.pderiv j (g i) =
      MvPolynomial.aeval g p * MvPolynomial.pderiv j (g k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, map_one, mul_one]; ring
    · have hki : k ≠ i := Ne.symm hik
      simp only [hik, hki, ↓reduceIte, map_zero, mul_zero]; ring

private theorem pderiv_totalDegree_lt {F : Type*} [Field F] {m : ℕ}
    {P : MvPolynomial (Fin m) F} {i : Fin m} (hne : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hsup : (MvPolynomial.pderiv i P).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hne
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
    obtain ⟨s, hs⟩ := hsup
    have hc : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_pderiv] at hc
    have hp : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h => by simp [h] at hc
    have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hp
    have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
      Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hmem
    have hpos : 0 < (s + Finsupp.single i 1).sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    exact Nat.lt_of_lt_of_le hpos hle)]
  intro s hs
  have hc : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hc
  have hp : P.coeff (s + Finsupp.single i 1) ≠ 0 := fun h => by simp [h] at hc
  have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hp
  have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private theorem exists_pderiv_ne_zero_of_totalDegree_pos {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {P : MvPolynomial (Fin m) F} (hpos : 0 < P.totalDegree) :
    ∃ i : Fin m, MvPolynomial.pderiv i P ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∀ s ∈ P.support, s.sum (fun _ e => e) = 0 := by
    intro s hs
    have hcs : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hzero : ∀ i : Fin m, s i = 0 := by
      intro i
      by_contra hsi
      have h1 : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hsi
      let t : Fin m →₀ ℕ := s - Finsupp.single i 1
      have hts : t + Finsupp.single i 1 = s := by
        ext j
        change s j - Finsupp.single i 1 j + Finsupp.single i 1 j = s j
        by_cases hji : i = j
        · subst hji; simp [Nat.sub_add_cancel h1]
        · simp [hji]
      have hcoeff := congrArg (fun q : MvPolynomial (Fin m) F => q.coeff t) (hall i)
      rw [MvPolynomial.coeff_pderiv, hts, MvPolynomial.coeff_zero] at hcoeff
      have hti : (t i : F) + 1 = (s i : F) := by
        have hti' : t i + 1 = s i := by
          have := congrFun (congrArg DFunLike.coe hts) i
          simpa [Finsupp.single_apply] using this
        exact_mod_cast hti'
      rw [hti] at hcoeff
      have hsiF : (s i : F) ≠ 0 := Nat.cast_ne_zero.mpr hsi
      exact hcs (mul_left_cancel₀ hsiF (by rw [mul_comm, hcoeff, mul_zero]))
    have hs0 : s = 0 := by ext i; exact hzero i
    subst hs0; simp
  have htd0 : P.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    exact le_antisymm (Finset.sup_le fun s hs => le_of_eq (h0 s hs)) (Nat.zero_le _)
  omega

/-- Elementary char-0 Jacobian injectivity criterion: if the `m × m` Jacobian submatrix
`(∂_{piv j} g_i)` has nonzero determinant at some point `x₀ : Fin n → F`, then
`aeval g : F[X_0..X_{m-1}] →ₐ[F] F[X_0..X_{n-1}]` is injective. -/
theorem mvPolynomial_aeval_injective_of_jac_det_ne_zero {F : Type*} [Field F] [CharZero F]
    {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) F)
    (piv : Fin m → Fin n) (x₀ : Fin n → F)
    (hdet : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (piv j) (g i))).det ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := F) g) := by
  let J : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) F) :=
    Matrix.of fun i j => MvPolynomial.pderiv (piv j) (g i)
  have hdet_poly : J.det ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval x₀) h0
    rw [map_zero] at hev
    have hmap : MvPolynomial.eval x₀ J.det =
        ((MvPolynomial.eval x₀).mapMatrix J).det :=
      RingHom.map_det (MvPolynomial.eval x₀) J
    rw [hmap] at hev
    exact hdet hev
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  classical
  have hex : ∃ d : ℕ, ∃ Q : MvPolynomial (Fin m) F,
      Q ≠ 0 ∧ MvPolynomial.aeval g Q = 0 ∧ Q.totalDegree = d :=
    ⟨P.totalDegree, P, hPne, hP, rfl⟩
  let dmin := Nat.find hex
  obtain ⟨Q, hQne, hQ0, hQdeg⟩ := Nat.find_spec hex
  by_cases hd0 : dmin = 0
  · have hQt0 : Q.totalDegree = 0 := hQdeg.trans hd0
    have hQc : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQt0
    rw [hQc, MvPolynomial.aeval_C] at hQ0
    have hc0 : Q.coeff 0 = 0 := MvPolynomial.C_injective _ _ (hQ0.trans (map_zero _).symm)
    exact hQne (by rw [hQc, hc0, map_zero])
  · have hpos : 0 < Q.totalDegree := by omega
    obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_totalDegree_pos hpos
    let v : Fin m → MvPolynomial (Fin n) F := fun i => MvPolynomial.aeval g (MvPolynomial.pderiv i Q)
    have hJTv : J.transpose.mulVec v = 0 := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, J,
        Matrix.of_apply, v]
      have hcr := mvPolynomial_chain_rule g Q (piv j)
      rw [hQ0, map_zero] at hcr
      calc
        ∑ i : Fin m, MvPolynomial.pderiv (piv j) (g i) * MvPolynomial.aeval g (MvPolynomial.pderiv i Q)
          = ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i Q) * MvPolynomial.pderiv (piv j) (g i) :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := hcr.symm
    have hadj := congrArg (fun u => J.transpose.adjugate.mulVec u) hJTv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
    have hvi₀ : J.det * v i₀ = 0 := by
      have := congrFun hadj i₀
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    have hv0 : v i₀ = 0 := (mul_eq_zero.mp hvi₀).resolve_left hdet_poly
    have hlt : (MvPolynomial.pderiv i₀ Q).totalDegree < dmin := by
      dsimp only [dmin]; rw [← hQdeg]; exact pderiv_totalDegree_lt hi₀
    exact Nat.find_min hex hlt ⟨MvPolynomial.pderiv i₀ Q, hi₀, hv0, rfl⟩

/-- Elementary pigeonhole algebraicity: if `φ : F[X_0..X_{n-1}] →ₐ[F] F[X_0..X_{n-1}]` is
injective, then every `f ∈ F[X_0..X_{n-1}]` satisfies a nonzero polynomial over `range φ`. -/
theorem exists_nonzero_poly_relation_of_injective_mvPoly_end {F : Type*} [Field F] {n : ℕ}
    (φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F) (_hφ : Function.Injective φ)
    (f : MvPolynomial (Fin n) F) :
    ∃ (N : ℕ) (P : Fin (N + 1) → MvPolynomial (Fin n) F),
      (∃ k, P k ≠ 0) ∧ (∑ k : Fin (N + 1), φ (P k) * f ^ k.val) = 0 := by
  let D : ℕ := (Finset.univ.sup fun i : Fin n => (φ (MvPolynomial.X i)).totalDegree) + 1
  let d : ℕ := f.totalDegree + 1
  let B : ℕ := n * D + d + 1
  let N : ℕ := B ^ n
  let M : ℕ := N * (n * D + d)
  let Ix := (Fin n → Fin (N + 1)) × Fin (N + 1)
  let Targ := Fin n → Fin (M + 1)
  have hcard_lt : Fintype.card Targ < Fintype.card Ix := by
    simp only [Targ, Ix, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    have hBpos : 1 ≤ B := by omega
    have hNpos : 1 ≤ N := Nat.one_le_pow n B hBpos
    have hM1 : M + 1 ≤ N * B := by
      have : M + 1 = N * (n * D + d) + 1 := rfl
      have hle : 1 ≤ N := hNpos
      have hNB : N * B = N * (n * D + d) + N := by simp [B, mul_add]
      omega
    calc
      (M + 1) ^ n ≤ (N * B) ^ n := Nat.pow_le_pow_left hM1 n
      _ = N ^ n * B ^ n := mul_pow N B n
      _ = N ^ n * N := rfl
      _ = N ^ (n + 1) := (pow_succ N n).symm
      _ < (N + 1) ^ (n + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (Nat.succ_ne_zero n)
      _ = (N + 1) ^ n * (N + 1) := pow_succ (N + 1) n
  let monoOf : (Fin n → Fin (N + 1)) → MvPolynomial (Fin n) F :=
    fun α => ∏ i : Fin n, (MvPolynomial.X i) ^ (α i).val
  let img : Ix → MvPolynomial (Fin n) F := fun p => φ (monoOf p.1) * f ^ p.2.val
  have himg_deg : ∀ p : Ix, (img p).totalDegree ≤ M := by
    intro ⟨α, k⟩
    have hmono : (φ (monoOf α)).totalDegree ≤ n * (N * D) := by
      have hprod : φ (monoOf α) = ∏ i : Fin n, (φ (MvPolynomial.X i)) ^ (α i).val := by
        simp [monoOf, map_prod, map_pow]
      rw [hprod]
      calc
        (∏ i : Fin n, (φ (MvPolynomial.X i)) ^ (α i).val).totalDegree
          ≤ ∑ i : Fin n, ((φ (MvPolynomial.X i)) ^ (α i).val).totalDegree := by
            have hprod_deg : ∀ (s : Finset (Fin n)),
                (∏ i ∈ s, (φ (MvPolynomial.X i)) ^ (α i).val).totalDegree ≤
                  ∑ i ∈ s, ((φ (MvPolynomial.X i)) ^ (α i).val).totalDegree := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha]
                exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
            exact hprod_deg Finset.univ
        _ ≤ ∑ i : Fin n, (α i).val * (φ (MvPolynomial.X i)).totalDegree :=
            Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
        _ ≤ ∑ _i : Fin n, N * D := by
            refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt_succ (α i).isLt) ?_
            have hle : (φ (MvPolynomial.X i)).totalDegree ≤
                Finset.univ.sup (fun j : Fin n => (φ (MvPolynomial.X j)).totalDegree) :=
              Finset.le_sup (f := fun j : Fin n => (φ (MvPolynomial.X j)).totalDegree) (Finset.mem_univ i)
            omega
        _ = n * (N * D) := by simp
    have hfk : (f ^ k.val).totalDegree ≤ N * d := by
      calc
        (f ^ k.val).totalDegree ≤ k.val * f.totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ N * d := Nat.mul_le_mul (Nat.le_of_lt_succ k.isLt) (by omega)
    calc
      (img (α, k)).totalDegree ≤ (φ (monoOf α)).totalDegree + (f ^ k.val).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ n * (N * D) + N * d := Nat.add_le_add hmono hfk
      _ = M := by simp [M]; ring
  let L : (Ix → F) →ₗ[F] (Targ → F) :=
    { toFun := fun c β => (∑ p : Ix, c p • img p).coeff (Finsupp.equivFunOnFinite.symm fun i => (β i).val)
      map_add' := fun c₁ c₂ => by
        funext β
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, MvPolynomial.coeff_add]
      map_smul' := fun r c => by
        funext β
        change (∑ p : Ix, (r * c p) • img p).coeff _ = r * (∑ p : Ix, c p • img p).coeff _
        have hsum : (∑ p : Ix, (r * c p) • img p) = r • ∑ p : Ix, c p • img p := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun p _ => mul_smul r (c p) (img p)
        rw [hsum, MvPolynomial.coeff_smul, smul_eq_mul] }
  have hfin_lt : Module.finrank F (Targ → F) < Module.finrank F (Ix → F) := by
    simpa [Module.finrank_pi] using hcard_lt
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hcne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hLc : L c = 0 := LinearMap.mem_ker.mp hc_mem
  have hsum0 : (∑ p : Ix, c p • img p) = 0 := by
    ext e
    rw [MvPolynomial.coeff_zero]
    by_cases hbound : ∀ i : Fin n, e i ≤ M
    · let β : Targ := fun i => ⟨e i, Nat.lt_succ_of_le (hbound i)⟩
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (β i).val) = e := by
        ext i; simp [β]
      have h0 := congrFun hLc β
      simpa [L, heq] using h0
    · push Not at hbound
      obtain ⟨i, hi⟩ := hbound
      by_contra hne
      have hmem : e ∈ (∑ p : Ix, c p • img p).support := MvPolynomial.mem_support_iff.mpr hne
      have hdeg_e : e.sum (fun _ v => v) ≤ (∑ p : Ix, c p • img p).totalDegree :=
        Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ v => v) hmem
      have hsum_deg : (∑ p : Ix, c p • img p).totalDegree ≤ M := by
        have haux : ∀ s : Finset Ix, (∑ p ∈ s, c p • img p).totalDegree ≤ M := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact (MvPolynomial.totalDegree_add _ _).trans
              (max_le ((MvPolynomial.totalDegree_smul_le (c a) (img a)).trans (himg_deg a)) ih)
        exact haux Finset.univ
      have hei : e i ≤ e.sum (fun _ v => v) := by
        by_cases h0 : e i = 0
        · omega
        · exact Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
      omega
  let P : Fin (N + 1) → MvPolynomial (Fin n) F := fun k =>
    ∑ α : Fin n → Fin (N + 1), c (α, k) • monoOf α
  refine ⟨N, P, ?_, ?_⟩
  · have ⟨p0, hp0⟩ : ∃ p : Ix, c p ≠ 0 := Function.ne_iff.mp hcne
    refine ⟨p0.2, fun hPk0 => hp0 ?_⟩
    have hcoeff := congrArg (fun q : MvPolynomial (Fin n) F =>
      q.coeff (Finsupp.equivFunOnFinite.symm fun i => (p0.1 i).val)) hPk0
    dsimp only [P] at hcoeff
    rw [MvPolynomial.coeff_zero, mv_coeff_sum] at hcoeff
    have hmono_eq : ∀ α : Fin n → Fin (N + 1),
        monoOf α = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (α i).val) (1 : F) := by
      intro α
      simp only [monoOf, MvPolynomial.X_pow_eq_monomial]
      have hprod : ∀ (s : Finset (Fin n)),
          (∏ i ∈ s, MvPolynomial.monomial (Finsupp.single i (α i).val) (1 : F)) =
            MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (α i).val) (1 : F) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul, one_mul, Finset.sum_insert ha]
      rw [hprod Finset.univ]
      refine congrArg (fun m => MvPolynomial.monomial m (1 : F)) ?_
      ext j
      have hsumj : ∀ s : Finset (Fin n),
          (∑ i ∈ s, Finsupp.single i (α i).val) j = if j ∈ s then (α j).val else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · have haj : a ≠ j := Ne.symm hja
            simp [hja, haj]
      rw [hsumj Finset.univ]
      simp
    simp_rw [hmono_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single p0.1] at hcoeff
    · simpa using hcoeff
    · intro α _ hα
      have hneq : Finsupp.equivFunOnFinite.symm (fun i => (α i).val) ≠
          Finsupp.equivFunOnFinite.symm (fun i => (p0.1 i).val) := by
        intro heq
        apply hα; funext i; apply Fin.ext
        have := congrFun (congrArg DFunLike.coe heq) i
        simpa using this
      simp [hneq]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · calc
      ∑ k : Fin (N + 1), φ (P k) * f ^ k.val
        = ∑ k : Fin (N + 1), ∑ α : Fin n → Fin (N + 1), c (α, k) • img (α, k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [P, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, img]
      _ = ∑ p : Ix, c p • img p := by
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun p : Ix => c p • img p)).symm
      _ = 0 := hsum0

private abbrev ExpDeg (k : ℕ) := { e : Exp // e 0 + e 1 + e 2 + e 3 = k }

private instance (k : ℕ) : DecidableEq (ExpDeg k) := Classical.decEq _

private instance (k : ℕ) : Fintype (ExpDeg k) :=
  let emb : ExpDeg k ↪ (Fin 4 → Fin (k + 1)) :=
    ⟨fun e i => ⟨e.1 i, by have h := e.2; fin_cases i <;> dsimp at * <;> omega⟩,
     fun a b hab => by
      apply Subtype.ext; ext i
      simpa using congrArg Fin.val (congrFun hab i)⟩
  Fintype.ofInjective emb emb.injective

/-- Universal seed-to-generic Sylvester degree-`D` ideal membership lifting:
if homogeneous polynomials `g j ∈ (ℂ[z])[a,b,c,d]` of degrees `d j ≤ D` have the property that
at `z₀ : Fin n → ℂ` every degree-`D` monomial lies homogeneously in `∑ q_j g_j(z₀)`, then there
exists `δ ∈ ℂ[z]` with `eval z₀ δ ≠ 0` such that over ANY `CommRing B` with `θ : ℂ[z] →+* B`
mapping `δ` to a unit, every degree-`D` monomial in `B[a,b,c,d]` lies homogeneously in
`∑ q_j (map θ (g j))`. -/
theorem sylvester_degD_surj_of_seed {n r D : ℕ}
    (d : Fin r → ℕ) (hd : ∀ j, d j ≤ D)
    (g : Fin r → MvPolynomial (Fin 4) (MvPolynomial (Fin n) ℂ))
    (hg : ∀ j, (g j).IsHomogeneous (d j))
    (z₀ : Fin n → ℂ)
    (hseed : ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
      ∃ q : Fin r → MvPolynomial (Fin 4) ℂ,
        (∀ j, (q j).IsHomogeneous (D - d j)) ∧
        MvPolynomial.monomial e (1 : ℂ) =
          ∑ j : Fin r, q j * MvPolynomial.map (MvPolynomial.eval z₀) (g j)) :
    ∃ δ : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval z₀ δ ≠ 0 ∧
      ∀ {B : Type*} [CommRing B] (θ : MvPolynomial (Fin n) ℂ →+* B),
        IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
          ∃ q : Fin r → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (D - d j)) ∧
            MvPolynomial.monomial e (1 : B) =
              ∑ j : Fin r, q j * MvPolynomial.map θ (g j) := by
  let Col := Σ j : Fin r, ExpDeg (D - d j)
  let S : Matrix (ExpDeg D) Col (MvPolynomial (Fin n) ℂ) :=
    fun row col => (MvPolynomial.monomial col.2.1 1 * g col.1).coeff row.1
  let S0 : Matrix (ExpDeg D) Col ℂ := S.map (MvPolynomial.eval z₀)
  -- Express each standard basis vector `e : ExpDeg D` as `S0.mulVec (w e)` using `hseed`:
  have hcol_surj : ∀ row : ExpDeg D, ∃ w : Col → ℂ, S0.mulVec w = Pi.single row 1 := by
    intro row
    obtain ⟨q, hq_hom, hq_eq⟩ := hseed row.1 row.2
    refine ⟨fun col => (q col.1).coeff col.2.1, ?_⟩
    funext row'
    simp only [Matrix.mulVec, dotProduct, S0, Matrix.map_apply, Pi.single_apply]
    dsimp only [S]
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff row'.1) hq_eq
    rw [MvPolynomial.coeff_monomial, mv_coeff_sum] at hcoeff
    have hside : (∑ col : Col,
        (MvPolynomial.eval z₀) ((MvPolynomial.monomial col.2.1 1 * g col.1).coeff row'.1) *
          (q col.1).coeff col.2.1) =
        ∑ j : Fin r, (q j * MvPolynomial.map (MvPolynomial.eval z₀) (g j)).coeff row'.1 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hqj : q j = ∑ m : ExpDeg (D - d j), MvPolynomial.monomial m.1 ((q j).coeff m.1) := by
        ext e
        rw [mv_coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        by_cases he : e 0 + e 1 + e 2 + e 3 = D - d j
        · rw [Finset.sum_eq_single ⟨e, he⟩]
          · simp
          · intro b _ hb; simp [show b.1 ≠ e from fun h => hb (Subtype.ext h)]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · have h0 : (q j).coeff e = 0 := by
            by_contra hqne
            exact he (isHomogeneous_coeff_deg (hq_hom j) hqne)
          rw [h0]
          symm
          apply Finset.sum_eq_zero
          intro b _
          have hne : b.1 ≠ e := fun h => he (h ▸ b.2)
          simp [hne]
      conv_rhs => rw [hqj, Finset.sum_mul, mv_coeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsm : MvPolynomial.monomial m.1 ((q j).coeff m.1) =
          (q j).coeff m.1 • MvPolynomial.monomial m.1 (1 : ℂ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
        ← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, RingHom.map_one, mul_comm]
    rw [hside, ← hcoeff]
    by_cases hrr : row' = row
    · subst hrr; simp
    · have hne : row.1 ≠ row'.1 := fun h => hrr (Subtype.ext h.symm)
      simp [hrr, hne]
  -- Extract a right inverse `W` of `S0`!
  choose wOf hwOf using hcol_surj
  let W : Matrix Col (ExpDeg D) ℂ := fun col row => wOf row col
  have hS0W : S0 * W = 1 := by
    ext r1 r2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := congrFun (hwOf r2) r1
    simpa [Matrix.mulVec, dotProduct, W, Pi.single_apply, eq_comm] using this
  -- Lift `W` to a constant matrix over `MvPolynomial (Fin n) ℂ`!
  let Wpoly : Matrix Col (ExpDeg D) (MvPolynomial (Fin n) ℂ) := W.map MvPolynomial.C
  let Mpoly : Matrix (ExpDeg D) (ExpDeg D) (MvPolynomial (Fin n) ℂ) := S * Wpoly
  let δ : MvPolynomial (Fin n) ℂ := Mpoly.det
  have hδ0 : MvPolynomial.eval z₀ δ ≠ 0 := by
    have hmap : MvPolynomial.eval z₀ Mpoly.det = ((MvPolynomial.eval z₀).mapMatrix Mpoly).det :=
      RingHom.map_det (MvPolynomial.eval z₀) Mpoly
    have hMeval : (MvPolynomial.eval z₀).mapMatrix Mpoly = 1 := by
      rw [← hS0W]
      ext r1 r2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.mul_apply, map_sum,
        map_mul, Wpoly, MvPolynomial.eval_C, S0]
    rw [show δ = Mpoly.det from rfl, hmap, hMeval, Matrix.det_one]
    exact one_ne_zero
  refine ⟨δ, hδ0, ?_⟩
  intro B _ θ hunit e he
  let SB : Matrix (ExpDeg D) Col B := S.map θ
  let WB : Matrix Col (ExpDeg D) B := Wpoly.map θ
  let MB : Matrix (ExpDeg D) (ExpDeg D) B := Mpoly.map θ
  have hMB_eq : MB = SB * WB := by
    ext r1 r2
    simp [MB, SB, WB, Mpoly, Matrix.mul_apply]
  have hMB_det : IsUnit MB.det := by
    have hdet : MB.det = θ δ := by
      change (θ.mapMatrix Mpoly).det = θ Mpoly.det
      exact (RingHom.map_det θ Mpoly).symm
    rw [hdet]; exact hunit
  let e' : ExpDeg D := ⟨e, he⟩
  -- `MB * MB⁻¹ = 1`, so `SB * (WB * MB⁻¹) = 1`!
  let invCol : Col → B := fun col => (WB * MB⁻¹) col e'
  refine ⟨fun j => ∑ m : ExpDeg (D - d j), MvPolynomial.monomial m.1 (invCol ⟨j, m⟩), ?_, ?_⟩
  · intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro m _
    apply MvPolynomial.isHomogeneous_monomial
    rw [exp_degree_eq]; exact m.2
  · ext m_exp
    rw [MvPolynomial.coeff_monomial, mv_coeff_sum]
    have hterm : ∀ j : Fin r,
        ((∑ m : ExpDeg (D - d j), MvPolynomial.monomial m.1 (invCol ⟨j, m⟩)) *
          MvPolynomial.map θ (g j)).coeff m_exp =
        ∑ m : ExpDeg (D - d j),
          invCol ⟨j, m⟩ * θ ((MvPolynomial.monomial m.1 1 * g j).coeff m_exp) := by
      intro j
      rw [Finset.sum_mul, mv_coeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsm : MvPolynomial.monomial m.1 (invCol ⟨j, m⟩) =
          invCol ⟨j, m⟩ • MvPolynomial.monomial m.1 (1 : B) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul,
        ← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, θ.map_one]
    simp_rw [hterm]
    by_cases hmD : m_exp 0 + m_exp 1 + m_exp 2 + m_exp 3 = D
    · let m' : ExpDeg D := ⟨m_exp, hmD⟩
      have hprod : (∑ j : Fin r, ∑ m : ExpDeg (D - d j),
          invCol ⟨j, m⟩ * θ ((MvPolynomial.monomial m.1 1 * g j).coeff m_exp)) =
          (SB * (WB * MB⁻¹)) m' e' := by
        rw [Matrix.mul_apply, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        change invCol ⟨j, m⟩ * SB m' ⟨j, m⟩ = SB m' ⟨j, m⟩ * invCol ⟨j, m⟩
        exact mul_comm _ _
      rw [hprod, ← Matrix.mul_assoc, ← hMB_eq, Matrix.mul_nonsing_inv _ hMB_det, Matrix.one_apply]
      by_cases hme : m' = e'
      · have : e = m_exp := (congrArg Subtype.val hme).symm
        simp [hme, this]
      · have hne : e ≠ m_exp := fun h => hme (Subtype.ext h.symm)
        simp [hme, hne]
    · have hne : e ≠ m_exp := fun h => hmD (h ▸ he)
      simp only [hne, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro m _
      have hhom : (MvPolynomial.monomial m.1 (1 : MvPolynomial (Fin n) ℂ) * g j).IsHomogeneous D := by
        have hm1 : (MvPolynomial.monomial m.1 (1 : MvPolynomial (Fin n) ℂ)).IsHomogeneous (D - d j) := by
          apply MvPolynomial.isHomogeneous_monomial
          rw [exp_degree_eq]; exact m.2
        have hmul := hm1.mul (hg j)
        rwa [Nat.sub_add_cancel (hd j)] at hmul
      have hc0 : (MvPolynomial.monomial m.1 (1 : MvPolynomial (Fin n) ℂ) * g j).coeff m_exp = 0 := by
        by_contra hnz
        exact hmD (isHomogeneous_coeff_deg hhom hnz)
      rw [hc0, map_zero, mul_zero]

end AlgToolkitProof

end FptNormContactMap

end

theorem solution : FptNormContactMap.AlgToolkitBundle where
  mvPolynomial_chain_rule := fun {_} _ {_ _} g P j =>
    FptNormContactMap.mvPolynomial_chain_rule g P j
  mvPolynomial_aeval_injective_of_jac_det_ne_zero := fun {_} _ _ {_ _} g piv x₀ hdet =>
    FptNormContactMap.mvPolynomial_aeval_injective_of_jac_det_ne_zero g piv x₀ hdet
  exists_nonzero_poly_relation_of_injective_mvPoly_end := fun {_} _ {_} φ hφ f =>
    FptNormContactMap.exists_nonzero_poly_relation_of_injective_mvPoly_end φ hφ f
  sylvester_degD_surj_of_seed := fun {_ _ _} d hd g hg z₀ hseed =>
    FptNormContactMap.sylvester_degD_surj_of_seed d hd g hg z₀ hseed
