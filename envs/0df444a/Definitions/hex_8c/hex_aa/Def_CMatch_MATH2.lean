-- Prove2me | Definitions.hex_8c.hex_aa.Def_CMatch_MATH2
-- name    : CMatch_MATH2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:10:09.649394+00:00
-- url     : https://prove2.me/theorems/8caa01e8-ab3f-5854-9a51-c917b8737d20
-- title:
--   Catalytic matching: Lemma 3.10 in determinant form
-- statement:
--   Pfaffian trailing-coefficient lemmas and the determinant form of Lemma 3.10 (threshold or perfect matching) used by Phase 2. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl
open Polynomial
section Pf
variable {R : Type} [CommRing R] {n : ℕ}
lemma pfS_congr {A A' : Matrix (Fin n) (Fin n) R} {X : Finset (Fin n)}
    (h : ∀ p ∈ X, ∀ q ∈ X, A p q = A' p q) : pfS A X = pfS A' X := by
  unfold pfS
  congr 1
  ext k l
  exact h _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
lemma zeroE_alt {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) (i j : Fin n) :
    IsAlt (zeroE A i j) := by
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · unfold zeroE; split_ifs
    · rfl
    · exact hA.1 p
  · unfold zeroE
    by_cases h1 : (q = i ∧ p = j) ∨ (q = j ∧ p = i)
    · have h2 : (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by tauto
      rw [if_pos h1, if_pos h2, neg_zero]
    · have h2 : ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by tauto
      rw [if_neg h1, if_neg h2, hA.2 p q]
lemma zeroE_comm (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : zeroE A i j = zeroE A j i := by
  ext p q; unfold zeroE
  by_cases h : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
  · rw [if_pos h, if_pos (Or.comm.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (Or.comm.mp h'))]
lemma zeroE_of_zero (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) (h1 : A i j = 0) (h2 : A j i = 0) :
    zeroE A i j = A := by
  ext p q; unfold zeroE
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.symm
    · exact h2.symm
  · rfl
lemma mem_erase2 {v y p : Fin n} (hp : p ∈ (Finset.univ.erase v).erase y) : p ≠ v ∧ p ≠ y :=
  ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1, (Finset.mem_erase.mp hp).1⟩
lemma pf_expand_zeroE (hPf : PfFacts) (v : Fin n) :
    ∃ ε : Fin n → ℤ, (∀ y, ε y = 1 ∨ ε y = -1) ∧ ∀ (A : Matrix (Fin n) (Fin n) R), IsAlt A →
      pfaff n A = ∑ y ∈ Finset.univ.erase v,
          (ε y : R) * A v y * pfS A ((Finset.univ.erase v).erase y) ∧
      ∀ y0, y0 ≠ v → pfaff n A - pfaff n (zeroE A v y0) =
        (ε y0 : R) * A v y0 * pfS A ((Finset.univ.erase v).erase y0) := by
  obtain ⟨ε, hε, hexp⟩ := hPf.expand (Finset.univ : Finset (Fin n)) v (Finset.mem_univ v)
  refine ⟨ε, hε, fun A hA => ?_⟩
  have hA' := hexp A hA
  rw [hPf.univ] at hA'
  refine ⟨hA', fun y0 hy0 => ?_⟩
  have hB := hexp (zeroE A v y0) (zeroE_alt hA v y0)
  rw [hPf.univ] at hB
  have hloc : ∀ y, pfS (zeroE A v y0) ((Finset.univ.erase v).erase y) =
      pfS A ((Finset.univ.erase v).erase y) := by
    intro y
    apply pfS_congr
    intro p hp q hq
    have hp' := (mem_erase2 hp).1
    have hq' := (mem_erase2 hq).1
    unfold zeroE
    rw [if_neg]
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hp' h1
    · exact hq' h2
  rw [hA', hB, ← Finset.sum_sub_distrib, Finset.sum_eq_single y0]
  · have : zeroE A v y0 v y0 = 0 := by unfold zeroE; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
    rw [this, hloc]; ring
  · intro y hy hne
    have hyv := Finset.ne_of_mem_erase hy
    have : zeroE A v y0 v y = A v y := by
      unfold zeroE; rw [if_neg]
      rintro (⟨-, h1⟩ | ⟨-, h2⟩)
      · exact hne h1
      · exact hyv h2
    rw [this, hloc, sub_self]
  · intro h; exact absurd (Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩) h
def altBlock (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun p q => if p = i ∨ p = j ∨ q = i ∨ q = j then
    (if p = i ∧ q = j then 1 else if p = j ∧ q = i then -1 else 0) else A p q
lemma altBlock_alt {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) {i j : Fin n} (hij : i ≠ j) :
    IsAlt (altBlock A i j) := by
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · unfold altBlock
    split_ifs with h1 h2 h3
    · exact absurd (h2.1.symm.trans h2.2) hij
    · exact absurd (h3.2.symm.trans h3.1) hij
    · rfl
    · exact hA.1 p
  · unfold altBlock
    by_cases hc : p = i ∨ p = j ∨ q = i ∨ q = j
    · rw [if_pos (by tauto), if_pos hc]
      by_cases h1 : p = i ∧ q = j
      · obtain ⟨rfl, rfl⟩ := h1; simp [hij, Ne.symm hij]
      by_cases h2 : p = j ∧ q = i
      · obtain ⟨rfl, rfl⟩ := h2; simp [hij, Ne.symm hij]
      have h1' : ¬(q = j ∧ p = i) := fun h => h1 ⟨h.2, h.1⟩
      have h2' : ¬(q = i ∧ p = j) := fun h => h2 ⟨h.2, h.1⟩
      rw [if_neg h2', if_neg h1', if_neg h1, if_neg h2, neg_zero]
    · rw [if_neg (by tauto), if_neg hc, hA.2 p q]
lemma pfaff_altBlock (hPf : PfFacts) {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) {i j : Fin n}
    (hij : i ≠ j) : ∃ e : R, (e = 1 ∨ e = -1) ∧
      pfaff n (altBlock A i j) = e * pfS A ((Finset.univ.erase i).erase j) := by
  obtain ⟨ε, hε, hexp⟩ := pf_expand_zeroE (R := R) hPf i
  have h := (hexp (altBlock A i j) (altBlock_alt hA hij)).1
  rw [h, Finset.sum_eq_single j]
  · refine ⟨ε j, by rcases hε j with h | h <;> simp [h], ?_⟩
    have h1 : altBlock A i j i j = 1 := by unfold altBlock; simp
    have h2 : pfS (altBlock A i j) ((Finset.univ.erase i).erase j) =
        pfS A ((Finset.univ.erase i).erase j) := by
      apply pfS_congr
      intro p hp q hq
      have hp' := mem_erase2 hp
      have hq' := mem_erase2 hq
      unfold altBlock
      rw [if_neg]
      rintro (h | h | h | h)
      · exact hp'.1 h
      · exact hp'.2 h
      · exact hq'.1 h
      · exact hq'.2 h
    rw [h1, h2, mul_one]
  · intro y hy hne
    have : altBlock A i j i y = 0 := by
      unfold altBlock
      rw [if_pos (Or.inl rfl), if_neg (fun h => hne h.2), if_neg (fun h => hij h.1)]
    rw [this, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩) h
lemma det_idRC (hPf : PfFacts) {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) {i j : Fin n}
    (hij : i ≠ j) : (idRC A i j).det = (pfS A ((Finset.univ.erase i).erase j)) ^ 2 := by
  set M1 := (idRC A i j).submatrix id (Equiv.swap i j) with hM1
  have hB : altBlock A i j = M1.updateCol i ((-1 : R) • fun p => M1 p i) := by
    ext p q
    simp only [hM1, altBlock, idRC, Matrix.updateCol_apply, Matrix.submatrix_apply, id,
      Pi.smul_apply, smul_eq_mul]
    by_cases hqi : q = i
    · subst hqi
      by_cases hpj : p = j
      · subst hpj; simp [hij, Ne.symm hij]
      · simp [hpj, hij, Ne.symm hij]
    · by_cases hqj : q = j
      · subst hqj
        by_cases hpi : p = i
        · subst hpi; simp [hij, Ne.symm hij]
        · simp [hpi, hij, Ne.symm hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
        by_cases hpi : p = i
        · subst hpi; simp [hqi, hqj, Ne.symm hqi]
        · by_cases hpj : p = j
          · subst hpj; simp [hqi, hqj, Ne.symm hqj, hpi]
          · simp [hqi, hqj, hpi, hpj]
  obtain ⟨e, he, hpf⟩ := pfaff_altBlock hPf hA hij
  calc (idRC A i j).det = (altBlock A i j).det := by
        rw [hB, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, hM1, Matrix.det_permute',
          Equiv.Perm.sign_swap hij]
        simp
    _ = (pfaff n (altBlock A i j)) ^ 2 := hPf.det_eq_sq _ (altBlock_alt hA hij)
    _ = _ := by rw [hpf]; rcases he with rfl | rfl <;> ring
end Pf
lemma wmat_alt {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (W : Fin n → Fin n → ℕ) :
    IsAlt (wmat G a W) := by
  refine ⟨fun p => by simp [wmat], fun p q => ?_⟩
  unfold wmat
  by_cases hadj : G.Adj p q
  · have hadj' := hadj.symm
    rcases lt_trichotomy p q with h | h | h
    · simp [hadj, hadj', h, not_lt_of_gt h]
    · exact absurd h (G.ne_of_adj hadj)
    · simp [hadj, hadj', h, not_lt_of_gt h]
  · have hadj' : ¬ G.Adj q p := fun h => hadj h.symm
    simp [hadj, hadj']
lemma tmat_eq_eval {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (W : Fin n → Fin n → ℕ) :
    (Polynomial.evalRingHom (1 : ℚ)).mapMatrix (wmat G a W) = tmat G a := by
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, wmat, tmat]
  split_ifs <;> simp [Polynomial.eval_monomial]
lemma det_ne_zero_of_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (h : M.rank = n) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  unfold Matrix.rank at h
  have h2 : Module.finrank ℚ (LinearMap.ker M.mulVecLin) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h2
  have : v ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hMv
  rw [h2, Submodule.mem_bot] at this
  exact hv this
lemma core_poly (F F' P : ℚ[X]) (hF : F ≠ 0) (hsum : F = F' + P)
    (hn : ¬ (F' ≠ 0 ∧ P ≠ 0 ∧ F'.natTrailingDegree = P.natTrailingDegree)) :
    P.coeff F.natTrailingDegree = if ¬ (F' ≠ 0 ∧ F'.natTrailingDegree = F.natTrailingDegree)
      then F.coeff F.natTrailingDegree else 0 := by
  by_cases hF' : F' = 0
  · subst hF'; rw [zero_add] at hsum; subst hsum; simp
  by_cases hP : P = 0
  · subst hP; rw [add_zero] at hsum; subst hsum; simp [hF']
  have hne : F'.natTrailingDegree ≠ P.natTrailingDegree := fun h => hn ⟨hF', hP, h⟩
  have htd : ∀ k : ℕ, F.coeff k ≠ 0 → (∀ m < k, F.coeff m = 0) → F.natTrailingDegree = k :=
    fun k h1 h2 => le_antisymm (natTrailingDegree_le_of_ne_zero h1) (le_natTrailingDegree hF h2)
  rcases lt_or_gt_of_ne hne with h | h
  · have hk : F.natTrailingDegree = F'.natTrailingDegree := by
      apply htd
      · rw [hsum, coeff_add, coeff_eq_zero_of_lt_natTrailingDegree h, add_zero]
        exact trailingCoeff_nonzero_iff_nonzero.mpr hF'
      · intro m hm
        rw [hsum, coeff_add, coeff_eq_zero_of_lt_natTrailingDegree hm,
          coeff_eq_zero_of_lt_natTrailingDegree (hm.trans h), add_zero]
    rw [hk, if_neg (not_not.mpr ⟨hF', rfl⟩), coeff_eq_zero_of_lt_natTrailingDegree h]
  · have hk : F.natTrailingDegree = P.natTrailingDegree := by
      apply htd
      · rw [hsum, coeff_add, coeff_eq_zero_of_lt_natTrailingDegree h, zero_add]
        exact trailingCoeff_nonzero_iff_nonzero.mpr hP
      · intro m hm
        rw [hsum, coeff_add, coeff_eq_zero_of_lt_natTrailingDegree hm,
          coeff_eq_zero_of_lt_natTrailingDegree (hm.trans h), add_zero]
    rw [hk, if_pos (fun hc => hne hc.2), hsum, coeff_add,
      coeff_eq_zero_of_lt_natTrailingDegree h, zero_add]
lemma key_poly (F F' R e : ℚ[X]) (α : ℚ) (w : ℕ) (he : e = 1 ∨ e = -1) (hα : α ≠ 0)
    (hF : F ≠ 0) (hP : F - F' = e * monomial w α * R)
    (hthr : ¬ (F' ^ 2 ≠ 0 ∧ R ^ 2 ≠ 0 ∧
      (F' ^ 2).natTrailingDegree = (R ^ 2).natTrailingDegree + 2 * w)) :
    (F - F').coeff F.natTrailingDegree =
      if ¬ (F' ^ 2 ≠ 0 ∧ (F' ^ 2).natTrailingDegree = (F ^ 2).natTrailingDegree)
      then F.coeff F.natTrailingDegree else 0 := by
  have hsq : ∀ p : ℚ[X], p ≠ 0 → (p ^ 2).natTrailingDegree = 2 * p.natTrailingDegree :=
    fun p hp => by rw [pow_two, natTrailingDegree_mul hp hp]; ring
  have hsq0 : ∀ p : ℚ[X], p ^ 2 ≠ 0 ↔ p ≠ 0 := fun p => pow_ne_zero_iff two_ne_zero
  have hmono : monomial w α ≠ 0 := by rwa [Ne, monomial_eq_zero_iff]
  have hP0 : F - F' ≠ 0 ↔ R ≠ 0 := by
    rw [hP]; rcases he with rfl | rfl
    · simp [hmono]
    · simp [hmono]
  have hPt : R ≠ 0 → (F - F').natTrailingDegree = w + R.natTrailingDegree := by
    intro hR; rw [hP]; rcases he with rfl | rfl
    · rw [one_mul, natTrailingDegree_mul hmono hR, natTrailingDegree_monomial hα]
    · rw [neg_one_mul, neg_mul, natTrailingDegree_neg, natTrailingDegree_mul hmono hR,
        natTrailingDegree_monomial hα]
  have hn : ¬ (F' ≠ 0 ∧ F - F' ≠ 0 ∧ F'.natTrailingDegree = (F - F').natTrailingDegree) := by
    rintro ⟨h1, h2, h3⟩
    have hR := hP0.mp h2
    apply hthr
    refine ⟨(hsq0 F').mpr h1, (hsq0 R).mpr hR, ?_⟩
    rw [hsq F' h1, hsq R hR, h3, hPt hR]; ring
  rw [core_poly F F' (F - F') hF (by ring) hn]
  by_cases hc : F' ≠ 0 ∧ F'.natTrailingDegree = F.natTrailingDegree
  · have h2 : F' ^ 2 ≠ 0 ∧ (F' ^ 2).natTrailingDegree = (F ^ 2).natTrailingDegree :=
      ⟨(hsq0 _).mpr hc.1, by rw [hsq _ hc.1, hsq _ hF, hc.2]⟩
    rw [if_neg (not_not.mpr hc), if_neg (not_not.mpr h2)]
  · have h2 : ¬ (F' ^ 2 ≠ 0 ∧ (F' ^ 2).natTrailingDegree = (F ^ 2).natTrailingDegree) := by
      rintro ⟨h1, h2⟩
      have h1' := (hsq0 _).mp h1
      rw [hsq _ h1', hsq _ hF] at h2
      exact hc ⟨h1', by omega⟩
    rw [if_pos hc, if_pos h2]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open Polynomial
open Classical
lemma edge_coeff (hPf : PfFacts) {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ)
    (W : Fin n → Fin n → ℕ) (ha : ∀ i j : Fin n, i < j → G.Adj i j → a i j ≠ 0)
    (hF : pfaff n (wmat G a W) ≠ 0) (i j : Fin n) (hij : i < j) (hadj : G.Adj i j)
    (hnt : ¬ thr G a W i j) :
    (pfaff n (wmat G a W) - pfaff n (zeroE (wmat G a W) i j)).coeff
        (pfaff n (wmat G a W)).natTrailingDegree =
      if inM G a W i j then (pfaff n (wmat G a W)).coeff (pfaff n (wmat G a W)).natTrailingDegree
      else 0 := by
  have hA : IsAlt (wmat G a W) := wmat_alt G a W
  obtain ⟨ε, hε, hexp⟩ := pf_expand_zeroE (R := ℚ[X]) hPf i
  have hdiff := (hexp (wmat G a W) hA).2 j hij.ne'
  have hAij : wmat G a W i j = monomial (W i j) (a i j) := by simp [wmat, hadj, hij]
  rw [hAij] at hdiff
  have hdet0 := hPf.det_eq_sq (zeroE (wmat G a W) i j) (zeroE_alt hA i j)
  have hdetI := det_idRC hPf hA hij.ne
  have hdetA := hPf.det_eq_sq (wmat G a W) hA
  unfold thr at hnt
  rw [hdet0, hdetI] at hnt
  have hinM : inM G a W i j ↔ ¬ ((pfaff n (zeroE (wmat G a W) i j)) ^ 2 ≠ 0 ∧
      ((pfaff n (zeroE (wmat G a W) i j)) ^ 2).natTrailingDegree =
        ((pfaff n (wmat G a W)) ^ 2).natTrailingDegree) := by
    unfold inM; rw [hdet0, hdetA]
    exact ⟨fun h => h.2, fun h => ⟨hadj, h⟩⟩
  rw [if_congr hinM rfl rfl]
  exact key_poly _ _ _ _ (a i j) (W i j) (by rcases hε j with h | h <;> simp [h])
    (ha i j hij hadj) hF hdiff hnt
theorem phase2Dichotomy (hPf : PfFacts) : Phase2Dichotomy := by
  intro n G a W ha hrank hthr
  have hA : IsAlt (wmat G a W) := wmat_alt G a W
  have hF : pfaff n (wmat G a W) ≠ 0 := by
    intro h0
    have hdetA := hPf.det_eq_sq (wmat G a W) hA
    have : (tmat G a).det = 0 := by
      rw [← tmat_eq_eval G a W, ← RingHom.map_det, hdetA, h0]; simp
    exact det_ne_zero_of_rank _ hrank this
  set F := pfaff n (wmat G a W) with hFdef
  set t := F.natTrailingDegree with ht
  set c := F.coeff t with hcdef
  have hc : c ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hF
  have hcount : ∀ v : Fin n, ((Finset.univ.erase v).filter
      (fun y => (v < y ∧ inM G a W v y) ∨ (y < v ∧ inM G a W y v))).card = 1 := by
    intro v
    obtain ⟨ε, hε, hexp⟩ := pf_expand_zeroE (R := ℚ[X]) hPf v
    have hsum : F = ∑ y ∈ Finset.univ.erase v, (F - pfaff n (zeroE (wmat G a W) v y)) := by
      rw [Finset.sum_congr rfl (fun y hy => (hexp (wmat G a W) hA).2 y (Finset.ne_of_mem_erase hy))]
      exact (hexp (wmat G a W) hA).1
    have hcoef : ∀ y ∈ Finset.univ.erase v, (F - pfaff n (zeroE (wmat G a W) v y)).coeff t =
        if ((v < y ∧ inM G a W v y) ∨ (y < v ∧ inM G a W y v)) then c else 0 := by
      intro y hy
      have hyv := Finset.ne_of_mem_erase hy
      rcases lt_or_gt_of_ne hyv with h | h
      · rw [zeroE_comm]
        have hq : ((v < y ∧ inM G a W v y) ∨ (y < v ∧ inM G a W y v)) ↔ inM G a W y v :=
          ⟨fun hh => hh.elim (fun h' => absurd (h'.1.trans h) (lt_irrefl _)) (fun h' => h'.2),
            fun hh => Or.inr ⟨h, hh⟩⟩
        rw [if_congr hq rfl rfl]
        by_cases hadj : G.Adj y v
        · exact edge_coeff hPf G a W ha hF y v h hadj (hthr y v h hadj)
        · have hadj' : ¬ G.Adj v y := fun h' => hadj h'.symm
          have hz : zeroE (wmat G a W) y v = wmat G a W :=
            zeroE_of_zero _ y v (by simp [wmat, hadj]) (by simp [wmat, hadj'])
          rw [hz, sub_self, coeff_zero, if_neg (fun hh => hadj hh.1)]
      · have hq : ((v < y ∧ inM G a W v y) ∨ (y < v ∧ inM G a W y v)) ↔ inM G a W v y :=
          ⟨fun hh => hh.elim (fun h' => h'.2) (fun h' => absurd (h'.1.trans h) (lt_irrefl _)),
            fun hh => Or.inl ⟨h, hh⟩⟩
        rw [if_congr hq rfl rfl]
        by_cases hadj : G.Adj v y
        · exact edge_coeff hPf G a W ha hF v y h hadj (hthr v y h hadj)
        · have hadj' : ¬ G.Adj y v := fun h' => hadj h'.symm
          have hz : zeroE (wmat G a W) v y = wmat G a W :=
            zeroE_of_zero _ v y (by simp [wmat, hadj]) (by simp [wmat, hadj'])
          rw [hz, sub_self, coeff_zero, if_neg (fun hh => hadj hh.1)]
    have hs := congrArg (fun p => p.coeff t) hsum
    rw [finsetSum_coeff, Finset.sum_congr rfl hcoef, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul] at hs
    have hk : (((Finset.univ.erase v).filter
        (fun y => (v < y ∧ inM G a W v y) ∨ (y < v ∧ inM G a W y v))).card : ℚ) = 1 :=
      mul_right_cancel₀ hc (by rw [one_mul]; exact hs.symm)
    exact_mod_cast hk
  refine ⟨fun p q h => ⟨h.1, h.2.1⟩, fun v => ?_⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hcount v)
  have hymem : y ∈ (Finset.univ.erase v).filter
      (fun y => (v < y ∧ inM G a W v y) ∨ (y < v ∧ inM G a W y v)) := by
    rw [hy]; exact Finset.mem_singleton_self y
  rw [Finset.mem_filter] at hymem
  obtain ⟨-, hQ⟩ := hymem
  have huniq : ∀ z, z ≠ v → ((v < z ∧ inM G a W v z) ∨ (z < v ∧ inM G a W z v)) → z = y := by
    intro z hz hQz
    have : z ∈ (Finset.univ.erase v).filter
        (fun y => (v < y ∧ inM G a W v y) ∨ (y < v ∧ inM G a W y v)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩, hQz⟩
    rw [hy] at this; exact Finset.mem_singleton.mp this
  rcases hQ with ⟨hvy, hin⟩ | ⟨hyv, hin⟩
  · refine ⟨(v, y), ⟨⟨hvy, hin⟩, Or.inl rfl⟩, ?_⟩
    rintro ⟨p, q⟩ ⟨⟨hpq, hpin⟩, hv⟩
    simp only at hpq hpin hv
    rcases hv with hv | hv
    · rw [← hv] at hpq hpin
      have := huniq q hpq.ne' (Or.inl ⟨hpq, hpin⟩)
      rw [← hv, this]
    · rw [← hv] at hpq hpin
      have := huniq p hpq.ne (Or.inr ⟨hpq, hpin⟩)
      rw [this] at hpq; exact absurd (hvy.trans hpq) (lt_irrefl _)
  · refine ⟨(y, v), ⟨⟨hyv, hin⟩, Or.inr rfl⟩, ?_⟩
    rintro ⟨p, q⟩ ⟨⟨hpq, hpin⟩, hv⟩
    simp only at hpq hpin hv
    rcases hv with hv | hv
    · rw [← hv] at hpq hpin
      have := huniq q hpq.ne' (Or.inl ⟨hpq, hpin⟩)
      rw [this] at hpq; exact absurd (hyv.trans hpq) (lt_irrefl _)
    · rw [← hv] at hpq hpin
      have := huniq p hpq.ne (Or.inr ⟨hpq, hpin⟩)
      rw [← hv, this]
end CatalyticMatching.Impl
end


