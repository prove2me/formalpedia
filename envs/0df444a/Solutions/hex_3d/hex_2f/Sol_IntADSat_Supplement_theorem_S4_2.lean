-- Prove2me | solution 1 for IntADSat.Supplement.theorem_S4_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:24:01.140894+00:00
-- url     : https://prove2.me/submissions/6701b10b-5f51-4eca-850a-6822690e3b34

import Mathlib
import Definitions.hex_18.hex_a1.Def_IntADSat_wordLattice
import Definitions.hex_cf.hex_a3.Def_IntADSat_wordModule
import Definitions.hex_44.hex_ba.Def_IntADSat_Supplement_MomentEquiv
import Definitions.hex_50.hex_f9.Def_IntADSat_Supplement_IsPointedIntertwiner
import Definitions.hex_c4.hex_c3.Def_IntADSat_Supplement_level

set_option autoImplicit false

open IntADSat.Supplement
open UniformADProbes.Trace
open Matrix

namespace P2M_3d2f90a7

open IntADSat

/-- integer vector cast to `ℚ` -/
def castV {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ := fun i => (v i : ℚ)

lemma castV_add {n : ℕ} (v w : Fin n → ℤ) : castV (v + w) = castV v + castV w := by
  funext i; simp [castV]

lemma castV_smul {n : ℕ} (c : ℤ) (v : Fin n → ℤ) : castV (c • v) = (c : ℚ) • castV v := by
  funext i; simp [castV]

lemma castV_zero {n : ℕ} : castV (0 : Fin n → ℤ) = 0 := by
  funext i; simp [castV]

lemma castV_injective {n : ℕ} : Function.Injective (castV : (Fin n → ℤ) → (Fin n → ℚ)) := by
  intro v w h
  funext i
  have := congrFun h i
  simpa [castV] using this

lemma castV_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    castV (M *ᵥ v) = (M.map (Int.cast : ℤ → ℚ)) *ᵥ castV v := by
  funext i
  have := RingHom.map_mulVec (Int.castRingHom ℚ) M v i
  simp only [Int.coe_castRingHom] at this
  exact this

lemma foldr_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) (A D : R) (l : List Bool) :
    f (l.foldr (fun b z => (if b then D else A) * z) 1) =
      l.foldr (fun b z => (if b then f D else f A) * z) 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons, map_mul, ih]
    cases b <;> simp

lemma map_wordEval {R S : Type} [Ring R] [Ring S] (f : R →+* S) (A D : R) (w : Word) :
    f (wordEval A D w) = wordEval (f A) (f D) w := foldr_map f A D w.toList

lemma foldr_intertwine {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℚ)
    (A D : Matrix (Fin n) (Fin n) ℚ) (A' D' : Matrix (Fin m) (Fin m) ℚ)
    (hA : Q * A = A' * Q) (hD : Q * D = D' * Q) (l : List Bool) :
    Q * (l.foldr (fun b z => (if b then D else A) * z) 1) =
      (l.foldr (fun b z => (if b then D' else A') * z) 1) * Q := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, ih, Matrix.mul_assoc]
    · simp only [if_true]
      rw [← Matrix.mul_assoc, hD, Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma castV_wordVec {k : ℕ} (K : SimpleGraph (Fin k)) (w : Word) :
    castV (wordVec K w) =
      (wordEval ((adjacency K).map (Int.cast : ℤ → ℚ)) ((degreeMatrix K).map (Int.cast : ℤ → ℚ)) w)
        *ᵥ (fun _ => 1) := by
  unfold wordVec
  rw [castV_mulVec]
  have := map_wordEval ((Int.castRingHom ℚ).mapMatrix) (adjacency K) (degreeMatrix K) w
  simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom] at this
  have h1 : castV (fun _ => (1 : ℤ)) = (fun _ => (1 : ℚ) : Fin k → ℚ) := by
    funext i; simp [castV]
  rw [this, h1]

lemma wordVec_transfer {m n : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (Q : Matrix (Fin m) (Fin n) ℚ)
    (he : Q *ᵥ (fun _ => (1 : ℚ)) = fun _ => 1)
    (hA : Q * (adjacency G).map (Int.cast : ℤ → ℚ) = (adjacency H).map (Int.cast : ℤ → ℚ) * Q)
    (hD : Q * (degreeMatrix G).map (Int.cast : ℤ → ℚ) =
      (degreeMatrix H).map (Int.cast : ℤ → ℚ) * Q)
    (w : Word) : Q *ᵥ castV (wordVec G w) = castV (wordVec H w) := by
  rw [castV_wordVec, castV_wordVec, Matrix.mulVec_mulVec]
  have := foldr_intertwine Q _ _ _ _ hA hD w.toList
  unfold wordEval
  rw [this, ← Matrix.mulVec_mulVec, he]

lemma lattice_transfer {m n : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (P : Matrix (Fin m) (Fin n) ℚ) (hP : ∀ w, P *ᵥ castV (wordVec G w) = castV (wordVec H w)) :
    ∀ v ∈ wordLattice G, ∃ v' ∈ wordLattice H, castV v' = P *ᵥ castV v := by
  intro v hv
  unfold wordLattice at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨wordVec H w, Submodule.subset_span ⟨w, rfl⟩, (hP w).symm⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp [castV_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', hxe⟩ := hx
    obtain ⟨y', hy', hye⟩ := hy
    exact ⟨x' + y', Submodule.add_mem _ hx' hy', by
      rw [castV_add, castV_add, Matrix.mulVec_add, hxe, hye]⟩
  | smul c x _ hx =>
    obtain ⟨x', hx', hxe⟩ := hx
    exact ⟨c • x', Submodule.smul_mem _ c hx', by
      rw [castV_smul, castV_smul, Matrix.mulVec_smul, hxe]⟩

lemma exists_matrix_range {n : ℕ} (N : Submodule ℤ (Fin n → ℤ)) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, LinearMap.range B.mulVecLin = N := by
  obtain ⟨k, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) N
  have hk : k ≤ n := by
    have hli : LinearIndependent ℤ (fun i => (bN i : Fin n → ℤ)) :=
      bN.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
    have := hli.fintype_card_le_finrank
    simpa using this
  let col : Fin n → (Fin n → ℤ) := fun j =>
    if h : j.val < k then (bN ⟨j.val, h⟩ : Fin n → ℤ) else 0
  refine ⟨Matrix.of fun i j => col j i, ?_⟩
  rw [Matrix.range_mulVecLin]
  have hcol : (Matrix.of fun i j => col j i).col = col := by
    funext j i; rfl
  rw [hcol]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [col]
    split_ifs with h
    · exact (bN ⟨j.val, h⟩).2
    · exact N.zero_mem
  · intro x hx
    have hsum := bN.sum_repr ⟨x, hx⟩
    have hx' : x = ∑ i, (bN.repr ⟨x, hx⟩ i) • (bN i : Fin n → ℤ) := by
      have := congrArg Subtype.val hsum
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hx']
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨⟨i.val, lt_of_lt_of_le i.2 hk⟩, ?_⟩
    simp [col, i.2]

lemma card_quot_range {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range B.mulVecLin) = B.det.natAbs := by
  by_cases hdet : B.det = 0
  · rw [hdet, Int.natAbs_zero]
    by_contra hne
    have : Finite ((Fin n → ℤ) ⧸ LinearMap.range B.mulVecLin) := Nat.finite_of_card_ne_zero hne
    set c := Nat.card ((Fin n → ℤ) ⧸ LinearMap.range B.mulVecLin) with hc_def
    have hX : ∀ j : Fin n, ∃ X : Fin n → ℤ, B *ᵥ X = (c : ℤ) • Pi.single j 1 := by
      intro j
      have h1 : c • (Submodule.Quotient.mk (Pi.single j 1) :
          (Fin n → ℤ) ⧸ LinearMap.range B.mulVecLin) = 0 := card_nsmul_eq_zero'
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
      obtain ⟨X, hX⟩ := h1
      refine ⟨X, ?_⟩
      rw [Matrix.mulVecLin_apply] at hX
      rw [hX]
      simp
    choose X hX using hX
    let Xm : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => X j i
    have hBX : B * Xm = (c : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      ext i j
      have := congrFun (hX j) i
      rw [Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct] at this
      simp only [Xm, Matrix.of_apply, this, Matrix.smul_apply, Pi.smul_apply, Matrix.one_apply,
        Pi.single_apply, smul_eq_mul]
    have hd := congrArg Matrix.det hBX
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    have hcpos : 0 < c := Nat.pos_of_ne_zero hne
    have : (c : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hcpos.ne')
    exact this hd.symm
  · have hinj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hdet
    let e := LinearEquiv.ofInjective B.mulVecLin hinj
    have h := Submodule.natAbs_det_equiv (LinearMap.range B.mulVecLin) e
    have hcomp : (LinearMap.range B.mulVecLin).subtype ∘ₗ
        AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ LinearMap.range B.mulVecLin) =
        B.mulVecLin := by
      ext x : 1
      rfl
    rw [← h, hcomp, ← Matrix.toLin'_apply', LinearMap.det_toLin']

lemma level_dvd {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℚ) (ℓ : ℕ)
    (h : ∀ i j, ∃ z : ℤ, (ℓ : ℚ) * Q i j = z) : level Q ∣ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact dvd_zero _
  have hmem : ∀ k : ℕ, 0 < k → (∀ i j, ∃ z : ℤ, (k : ℚ) * Q i j = z) →
      k ∈ {ℓ : ℕ | 0 < ℓ ∧ ∀ i j, ((ℓ : ℚ) * Q i j).den = 1} := by
    intro k hk hk'
    refine ⟨hk, fun i j => ?_⟩
    obtain ⟨z, hz⟩ := hk' i j
    rw [hz]; exact Rat.den_intCast z
  have hLS : level Q ∈ {ℓ : ℕ | 0 < ℓ ∧ ∀ i j, ((ℓ : ℚ) * Q i j).den = 1} :=
    Nat.sInf_mem ⟨ℓ, hmem ℓ hℓ h⟩
  obtain ⟨hLpos, hL⟩ := hLS
  by_contra hnd
  have hmod : 0 < ℓ % level Q := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hmS : ℓ % level Q ∈ {ℓ : ℕ | 0 < ℓ ∧ ∀ i j, ((ℓ : ℚ) * Q i j).den = 1} := by
    refine hmem _ hmod (fun i j => ?_)
    obtain ⟨z1, hz1⟩ := h i j
    have hz2 := hL i j
    rw [Rat.den_eq_one_iff] at hz2
    have hdiv : ℓ % level Q + level Q * (ℓ / level Q) = ℓ := Nat.mod_add_div ℓ (level Q)
    generalize ℓ / level Q = q at hdiv
    refine ⟨z1 - (q : ℤ) * ((level Q : ℚ) * Q i j).num, ?_⟩
    have hcast : ((ℓ % level Q : ℕ) : ℚ) = (ℓ : ℚ) - (level Q : ℚ) * (q : ℚ) := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast hdiv
    rw [hcast, Int.cast_sub, Int.cast_mul, hz2, ← hz1, Int.cast_natCast]
    ring
  have hle : level Q ≤ ℓ % level Q := Nat.sInf_le hmS
  exact absurd (Nat.mod_lt ℓ hLpos) (not_lt.mpr hle)

lemma mulVec_castV_single {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℚ) (c : ℕ) (j : Fin n)
    (i : Fin m) : (P *ᵥ castV (c • Pi.single j (1 : ℤ))) i = (c : ℚ) * P i j := by
  simp [castV, Matrix.mulVec, dotProduct, Pi.single_apply]
  ring

lemma exp_mul_integral {m n : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (P : Matrix (Fin m) (Fin n) ℚ)
    (hT : ∀ v ∈ wordLattice G, ∃ v' ∈ wordLattice H, castV v' = P *ᵥ castV v) :
    ∀ i j, ∃ z : ℤ,
      ((AddMonoid.exponent ((Fin n → ℤ) ⧸ wordLattice G) : ℕ) : ℚ) * P i j = z := by
  intro i j
  set c := AddMonoid.exponent ((Fin n → ℤ) ⧸ wordLattice G)
  have h1 : c • (Submodule.Quotient.mk (Pi.single j 1) : (Fin n → ℤ) ⧸ wordLattice G) = 0 :=
    AddMonoid.exponent_nsmul_eq_zero _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨v', _, hv'e⟩ := hT _ h1
  refine ⟨v' i, ?_⟩
  have := congrFun hv'e i
  rw [mulVec_castV_single] at this
  rw [← this]
  rfl

end P2M_3d2f90a7

open P2M_3d2f90a7 in
theorem solution {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (hn : 0 < n)
    (hG : Module.finrank ℚ (IntADSat.wordModule ℚ G) = n) (hμ : MomentEquiv G H)
    (Q : Matrix (Fin m) (Fin n) ℚ) (hQ : IsPointedIntertwiner G H Q) :
    Nat.card ((Fin n → ℤ) ⧸ IntADSat.wordLattice G) =
        Nat.card ((Fin m → ℤ) ⧸ IntADSat.wordLattice H) ∧
    level Q ∣ Nat.gcd (AddMonoid.exponent ((Fin n → ℤ) ⧸ IntADSat.wordLattice G))
        (AddMonoid.exponent ((Fin m → ℤ) ⧸ IntADSat.wordLattice H)) ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ Nat.card ((Fin n → ℤ) ⧸ IntADSat.wordLattice G) →
      (∀ i j, ¬ p ∣ (Q i j).den) ∧
      (∀ i j, ∃ z : ℤ_[p], (z : ℚ_[p]) = ((Q i j : ℚ) : ℚ_[p])) := by
  have hnm : n = m := by
    have := hμ 1
    simp [moment, IntADSat.wordVec, wordEval] at this
    exact_mod_cast this
  subst hnm
  obtain ⟨hQtQ, hQQt, hQe, hQA, hQD⟩ := hQ
  have hfwd : ∀ w, Q *ᵥ castV (IntADSat.wordVec G w) = castV (IntADSat.wordVec H w) :=
    wordVec_transfer G H Q hQe hQA hQD
  have hbwd : ∀ w, Qᵀ *ᵥ castV (IntADSat.wordVec H w) = castV (IntADSat.wordVec G w) := by
    intro w
    rw [← hfwd w, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  have tG := lattice_transfer G H Q hfwd
  have tH := lattice_transfer H G Qᵀ hbwd
  have hcG := exp_mul_integral G H Q tG
  have hcH' := exp_mul_integral H G Qᵀ tH
  have hcH : ∀ i j, ∃ z : ℤ,
      ((AddMonoid.exponent ((Fin n → ℤ) ⧸ IntADSat.wordLattice H) : ℕ) : ℚ) * Q i j = z := by
    intro i j
    obtain ⟨z, hz⟩ := hcH' j i
    exact ⟨z, by simpa [Matrix.transpose_apply] using hz⟩
  refine ⟨?_, Nat.dvd_gcd (level_dvd Q _ hcG) (level_dvd Q _ hcH), ?_⟩
  · -- index equality
    obtain ⟨B, hB⟩ := exists_matrix_range (IntADSat.wordLattice G)
    have hcol : ∀ j : Fin n, ∃ v' ∈ IntADSat.wordLattice H,
        castV v' = Q *ᵥ castV (B *ᵥ Pi.single j 1) := by
      intro j
      apply tG
      rw [← hB]
      exact ⟨Pi.single j 1, rfl⟩
    choose V hVmem hVeq using hcol
    let B' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => V j i
    have hB'map : B'.map (Int.cast : ℤ → ℚ) = Q * B.map (Int.cast : ℤ → ℚ) := by
      ext i j
      have := congrFun (hVeq j) i
      simp only [B', Matrix.map_apply, Matrix.of_apply]
      rw [show ((V j i : ℤ) : ℚ) = castV (V j) i from rfl, this, castV_mulVec,
        Matrix.mulVec_mulVec]
      simp [castV, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hB' : LinearMap.range B'.mulVecLin = IntADSat.wordLattice H := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have hc : B *ᵥ c ∈ IntADSat.wordLattice G := hB ▸ ⟨c, rfl⟩
        obtain ⟨v', hv', hv'e⟩ := tG _ hc
        have : B'.mulVecLin c = v' := by
          apply castV_injective
          rw [hv'e, Matrix.mulVecLin_apply, castV_mulVec, hB'map, castV_mulVec,
            Matrix.mulVec_mulVec]
        rw [this]; exact hv'
      · intro v' hv'
        obtain ⟨v, hv, hve⟩ := tH _ hv'
        rw [← hB] at hv
        obtain ⟨c, rfl⟩ := hv
        refine ⟨c, ?_⟩
        apply castV_injective
        rw [Matrix.mulVecLin_apply, castV_mulVec, hB'map, ← Matrix.mulVec_mulVec, ← castV_mulVec]
        rw [Matrix.mulVecLin_apply] at hve
        rw [hve, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    have hdet : B'.det.natAbs = B.det.natAbs := by
      have h1 : ((B'.det : ℤ) : ℚ) = Q.det * (B.det : ℚ) := by
        have e1 := RingHom.map_det (Int.castRingHom ℚ) B'
        have e2 := RingHom.map_det (Int.castRingHom ℚ) B
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom] at e1 e2
        rw [e1, hB'map, Matrix.det_mul, e2]
      have h2 : Q.det * Q.det = 1 := by
        have := congrArg Matrix.det hQtQ
        rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      rw [Int.natAbs_eq_iff_sq_eq]
      have h3 : ((B'.det ^ 2 : ℤ) : ℚ) = ((B.det ^ 2 : ℤ) : ℚ) := by
        rw [Int.cast_pow, Int.cast_pow, h1]
        calc (Q.det * (B.det : ℚ)) ^ 2 = (Q.det * Q.det) * (B.det : ℚ) ^ 2 := by ring
          _ = (B.det : ℚ) ^ 2 := by rw [h2, one_mul]
      exact_mod_cast h3
    rw [← hB, ← hB', card_quot_range, card_quot_range, hdet]
  · intro p _ hp
    have hcard_ne : Nat.card ((Fin n → ℤ) ⧸ IntADSat.wordLattice G) ≠ 0 := fun h =>
      hp (h ▸ dvd_zero p)
    have hexp_dvd : AddMonoid.exponent ((Fin n → ℤ) ⧸ IntADSat.wordLattice G) ∣
        Nat.card ((Fin n → ℤ) ⧸ IntADSat.wordLattice G) :=
      AddGroup.exponent_dvd_nat_card
    have hexp_pos : 0 < AddMonoid.exponent ((Fin n → ℤ) ⧸ IntADSat.wordLattice G) := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0] at hexp_dvd
      exact hcard_ne (Nat.eq_zero_of_zero_dvd hexp_dvd)
    have hden : ∀ i j, (Q i j).den ∣ AddMonoid.exponent ((Fin n → ℤ) ⧸ IntADSat.wordLattice G) := by
      intro i j
      obtain ⟨z, hz⟩ := hcG i j
      set c := AddMonoid.exponent ((Fin n → ℤ) ⧸ IntADSat.wordLattice G)
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hexp_pos.ne'
      have hq : Q i j = Rat.divInt z (c : ℤ) := by
        rw [Rat.divInt_eq_div]
        push_cast
        field_simp
        linarith [hz]
      have := Rat.den_dvd z (c : ℤ)
      rw [← hq] at this
      exact_mod_cast this
    have hnd : ∀ i j, ¬ p ∣ (Q i j).den := fun i j hpd =>
      hp (dvd_trans hpd (dvd_trans (hden i j) hexp_dvd))
    refine ⟨hnd, fun i j => ?_⟩
    exact ⟨⟨(Q i j : ℚ_[p]), Padic.norm_rat_le_one (hnd i j)⟩, rfl⟩
