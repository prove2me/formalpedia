-- Prove2me | Definitions.hex_32.hex_03.Def_HodgeComputerFPT_GlobalOneForm_LineAvoidHelpers
-- name    : HodgeComputerFPT_GlobalOneForm_LineAvoidHelpers
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:00:59.437602+00:00
-- url     : https://prove2.me/theorems/3203c4b3-0f21-5164-8a76-f0fe0d5624fe
-- title:
--   HodgeComputer definitions: GlobalOneForm LineAvoidHelpers
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_LineAvoidHelpers` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs
import Theorems.hex_9e.hex_1a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveProj_elim

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

universe u

lemma isHomogeneous_of_mul_eq_homogeneous {R : Type*} [CommRing R] [IsDomain R]
    {d n : ℕ} {F q : MvPolynomial (Fin 4) R} (hF0 : F ≠ 0) (hF : F.IsHomogeneous d)
    (hFq : (q * F).IsHomogeneous n) (hdn : d ≤ n) :
    q.IsHomogeneous (n - d) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveProj_elim.isHomogeneous_of_mul_eq_homogeneous hF0 hF hFq hdn

lemma isHomogeneous_of_dvd_homogeneous {κ : Type*} [Field κ] {d : ℕ} {F P : MvPolynomial (Fin 4) κ}
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous d) (hPnu : ¬ IsUnit P) (hdvd : P ∣ F) :
    ∃ dP : ℕ, 1 ≤ dP ∧ dP ≤ d ∧ P.IsHomogeneous dP :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveProj_elim.isHomogeneous_of_dvd_homogeneous hF0 hF hPnu hdvd

theorem special_fiber_no_surface_factor_of_relPrime_deg23
    {D L : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Algebra D L] [IsFractionRing D L]
    {F G : MvPolynomial (Fin 4) L}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hrel : IsRelPrime F G)
    {F₀ : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D)}
    (hF₀_hom : F₀.IsHomogeneous 2) (hF₀_ne : F₀ ≠ 0)
    (P : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D))
    (hP_prime : Prime P) (hP_dvd : P ∣ F₀) :
    let I_L := Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))
    let J_D := I_L.comap (MvPolynomial.map (algebraMap D L))
    let I_0 := Ideal.map (MvPolynomial.map (IsLocalRing.residue D)) J_D
    ¬ (I_0 ≤ Ideal.span ({P} : Set _)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveProj_elim.special_fiber_no_surface_factor_of_relPrime_deg23 (D := D) hF hG hF0 hG0 hrel hF₀_hom hF₀_ne P hP_prime hP_dvd

theorem nakayama_deg_4N_lift
    {D : Type*} [CommRing D] [IsLocalRing D]
    (J_D : Ideal (MvPolynomial (Fin 4) D))
    (hJ_hom : ∀ g ∈ J_D, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ J_D)
    (hIrr : ∀ j : Fin 4, ∃ N : ℕ,
      (MvPolynomial.X j : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D)) ^ N ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) ⊔
          Ideal.map (MvPolynomial.map (IsLocalRing.residue D)) J_D) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
      ∃ p q : MvPolynomial (Fin 4) D,
        p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
        f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J_D :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveProj_elim.nakayama_deg_4N_lift J_D hJ_hom hIrr

theorem homog_monic_H2_H3_of_nakayama {D : Type*} [CommRing D]
    (J_D : Ideal (MvPolynomial (Fin 4) D)) {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hNak : ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
      ∃ p q : MvPolynomial (Fin 4) D,
        p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
        f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J_D) :
    let m := (pairSetLt d₀).card
    1 ≤ m ∧
    (∃ H₂ : MvPolynomial (Fin 4) D, H₂ ∈ J_D ∧ H₂.IsHomogeneous m ∧
      (∀ e ∈ H₂.support, e 3 = 0) ∧ H₂.coeff (Finsupp.single 2 m) = 1) ∧
    (∃ H₃ : MvPolynomial (Fin 4) D, H₃ ∈ J_D ∧ H₃.IsHomogeneous m ∧
      (∀ e ∈ H₃.support, e 2 = 0) ∧ H₃.coeff (Finsupp.single 3 m) = 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveProj_elim.homog_monic_H2_H3_of_nakayama J_D hd₀ hNak

section LineAvoidProof

lemma eval_linChangeHom {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.eval v (linChangeHom M P) = MvPolynomial.eval (M.mulVec v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u i hu =>
    simp only [map_mul, hu, linChangeHom_X, MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C,
      Matrix.mulVec, dotProduct]

/-- Over an infinite (`CharZero`) field `K` inside a field `κ`, any nonzero `P ∈ κ[x₀, …, xₙ₋₁]`
is nonzero at some `K`-rational point `a : Fin n → K`. -/
theorem exists_eval_K_ne_zero {K κ : Type*} [Field K] [CharZero K] [Field κ] [Algebra K κ] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) κ), P ≠ 0 →
      ∃ a : Fin n → K, MvPolynomial.eval (fun i => algebraMap K κ (a i)) P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    have hP0 : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm; simp
    rw [hP0, MvPolynomial.eval_C]
    intro hc0
    exact hP (by rw [hP0, hc0, map_zero])
  | n + 1, P, hP => by
    classical
    let e := MvPolynomial.finSuccEquiv κ n
    have heP : e P ≠ 0 := fun h0 => hP (e.injective (h0.trans (map_zero e).symm))
    have hlc : (e P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heP
    obtain ⟨b, hb⟩ := exists_eval_K_ne_zero (K := K) (e P).leadingCoeff hlc
    let q : Polynomial κ := (e P).map (MvPolynomial.eval (fun i => algebraMap K κ (b i)))
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc := congrArg (fun f : Polynomial κ => f.coeff (e P).natDegree) hq0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hb hc
    have hfin : (Set.range (algebraMap K κ) ∩ (q.roots.toFinset : Set κ)).Finite :=
      (q.roots.toFinset.finite_toSet).subset Set.inter_subset_right
    have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    have hinf : (Set.range (algebraMap K κ)).Infinite :=
      Set.infinite_range_of_injective (algebraMap K κ).injective
    obtain ⟨y, ⟨x₀, rfl⟩, hy_not⟩ := (hinf.sdiff hfin).nonempty
    have hx₀_not : algebraMap K κ x₀ ∉ q.roots := fun hmem =>
      hy_not ⟨⟨x₀, rfl⟩, Multiset.mem_toFinset.mpr hmem⟩
    have hq_ev : q.eval (algebraMap K κ x₀) ≠ 0 := fun h0 =>
      hx₀_not ((Polynomial.mem_roots hq_ne).mpr h0)
    refine ⟨Fin.cons x₀ b, ?_⟩
    have hev_eq : ∀ Q : MvPolynomial (Fin (n + 1)) κ,
        ((e Q).map (MvPolynomial.eval (fun i => algebraMap K κ (b i)))).eval (algebraMap K κ x₀) =
          MvPolynomial.eval (fun i => algebraMap K κ ((Fin.cons x₀ b : Fin (n + 1) → K) i)) Q := by
      let lhsHom : MvPolynomial (Fin (n + 1)) κ →+* κ :=
        ((Polynomial.evalRingHom (algebraMap K κ x₀)).comp
          (Polynomial.mapRingHom (MvPolynomial.eval (fun i => algebraMap K κ (b i))))).comp
          e.toRingHom
      have hhom : lhsHom = MvPolynomial.eval (fun i => algebraMap K κ ((Fin.cons x₀ b : Fin (n + 1) → K) i)) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change ((e (MvPolynomial.C c)).map (MvPolynomial.eval (fun i => algebraMap K κ (b i)))).eval
            (algebraMap K κ x₀) = MvPolynomial.eval _ (MvPolynomial.C c)
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
          change ((Polynomial.C (MvPolynomial.C c)).map _).eval _ = _
          rw [Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
        · intro i
          change ((e (MvPolynomial.X i)).map (MvPolynomial.eval (fun i => algebraMap K κ (b i)))).eval
            (algebraMap K κ x₀) = MvPolynomial.eval _ (MvPolynomial.X i)
          rw [MvPolynomial.eval_X]
          refine Fin.cases ?_ ?_ i
          · dsimp only [e]
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X, Fin.cons_zero]
          · intro j
            dsimp only [e]
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X, Fin.cons_succ]
      intro Q; exact RingHom.congr_fun hhom Q
    rwa [← hev_eq P]

/-- Cyclic permutation `(0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0)` on `Fin 4` used to view `κ[x₀,x₁,x₂,x₃]`
as `κ[x₀,x₁,x₂][x₃]`. -/
def cycFin4 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Algebra equivalence `κ[x₀,x₁,x₂,x₃] ≃ₐ[κ] (κ[x₀,x₁,x₂])[X]` sending `X 3 ↦ Polynomial.X` and
`X i ↦ Polynomial.C (X i)` for `i ∈ {0, 1, 2}`. -/
noncomputable def mvFin4ToPoly3 (κ : Type*) [CommRing κ] :
    MvPolynomial (Fin 4) κ ≃ₐ[κ] Polynomial (MvPolynomial (Fin 3) κ) :=
  (MvPolynomial.renameEquiv κ cycFin4).trans (MvPolynomial.finSuccEquiv κ 3)

lemma mvFin4ToPoly3_X3 (κ : Type*) [CommRing κ] :
    mvFin4ToPoly3 κ (MvPolynomial.X 3) = Polynomial.X := by
  change MvPolynomial.finSuccEquiv κ 3 (MvPolynomial.rename cycFin4 (MvPolynomial.X 3)) = Polynomial.X
  rw [MvPolynomial.rename_X]; exact MvPolynomial.finSuccEquiv_X_zero

lemma mvFin4ToPoly3_X_castSucc (κ : Type*) [CommRing κ] (i : Fin 3) :
    mvFin4ToPoly3 κ (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  change MvPolynomial.finSuccEquiv κ 3 (MvPolynomial.rename cycFin4 (MvPolynomial.X i.castSucc)) = _
  rw [MvPolynomial.rename_X]
  have hc : cycFin4 i.castSucc = i.succ := by fin_cases i <;> rfl
  rw [hc, MvPolynomial.finSuccEquiv_X_succ]

lemma eval₂_mvFin4ToPoly3_poly {κ : Type*} [CommRing κ] (v : Fin 3 → κ)
    (P : MvPolynomial (Fin 4) κ) :
    (mvFin4ToPoly3 κ P).map (MvPolynomial.eval v) =
      MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.C (v 0), Polynomial.C (v 1), Polynomial.C (v 2), Polynomial.X] P := by
  let lhsHom : MvPolynomial (Fin 4) κ →+* Polynomial κ :=
    (Polynomial.mapRingHom (MvPolynomial.eval v)).comp (mvFin4ToPoly3 κ).toRingHom
  have hhom : lhsHom = MvPolynomial.eval₂Hom Polynomial.C
      ![Polynomial.C (v 0), Polynomial.C (v 1), Polynomial.C (v 2), Polynomial.X] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (mvFin4ToPoly3 κ (MvPolynomial.C c)).map (MvPolynomial.eval v) =
        MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.C c)
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      change (Polynomial.C (MvPolynomial.C c)).map (MvPolynomial.eval v) = _
      rw [Polynomial.map_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
    · intro i
      change (mvFin4ToPoly3 κ (MvPolynomial.X i)).map (MvPolynomial.eval v) =
        MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X']
      fin_cases i
      · change (mvFin4ToPoly3 κ (MvPolynomial.X (0 : Fin 3).castSucc)).map _ = _
        rw [mvFin4ToPoly3_X_castSucc, Polynomial.map_C, MvPolynomial.eval_X]; rfl
      · change (mvFin4ToPoly3 κ (MvPolynomial.X (1 : Fin 3).castSucc)).map _ = _
        rw [mvFin4ToPoly3_X_castSucc, Polynomial.map_C, MvPolynomial.eval_X]; rfl
      · change (mvFin4ToPoly3 κ (MvPolynomial.X (2 : Fin 3).castSucc)).map _ = _
        rw [mvFin4ToPoly3_X_castSucc, Polynomial.map_C, MvPolynomial.eval_X]; rfl
      · change (mvFin4ToPoly3 κ (MvPolynomial.X 3)).map _ = _
        rw [mvFin4ToPoly3_X3, Polynomial.map_X]; rfl
  exact RingHom.congr_fun hhom P

lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

lemma det_fin_four_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, show (-1 : R) ^ 2 = 1 by ring,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 by decide]
  norm_num [Fin.lt_def]
  ring

/-- Over any UFD (hence integrally closed domain) `R`, if `F, G ∈ R[X]` are relatively prime and
`F` is monic, then there exist `D_res ∈ R \ {0}` and `U, V ∈ R[X]` with `U * F + V * G = C D_res`. -/
theorem exists_resultant_bezout_of_isRelPrime_monic
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {F G : Polynomial R} (hF : F.Monic) (hrel : IsRelPrime F G) :
    ∃ (D_res : R) (U V : Polynomial R), D_res ≠ 0 ∧ U * F + V * G = Polynomial.C D_res := by
  classical
  let K3 := FractionRing R
  let ι : R →+* K3 := algebraMap R K3
  have hι : Function.Injective ι := IsFractionRing.injective R K3
  let FK := F.map ι
  let GK := G.map ι
  have hcop : IsCoprime FK GK := by
    refine isRelPrime_iff_isCoprime.mp ?_
    intro d hdF hdG
    by_contra hnu
    have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (hF.map ι).ne_zero hdF
    obtain ⟨dR, hdR_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K3 hF hdF
    have hlc_ne : d.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hd_ne
    have hdR_map : dR.map ι = d * Polynomial.C d.leadingCoeff⁻¹ := by
      have h1 := congrArg (· * Polynomial.C d.leadingCoeff⁻¹) hdR_eq
      rwa [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc_ne, Polynomial.C_1, mul_one] at h1
    have hdR_monic_K : (dR.map ι).Monic := by
      rw [hdR_map]; exact Polynomial.monic_mul_leadingCoeff_inv hd_ne
    have hdR_monic : dR.Monic := by
      rw [Polynomial.Monic, ← Polynomial.coeff_natDegree]
      apply hι
      rw [map_one, ← Polynomial.coeff_map, ← Polynomial.natDegree_map_eq_of_injective hι]
      exact hdR_monic_K.leadingCoeff
    have hdR_dvd_FK : dR.map ι ∣ FK := by
      rw [hdR_map]
      exact (associated_mul_unit_right d (Polynomial.C d.leadingCoeff⁻¹)
        (Polynomial.isUnit_C.mpr (inv_ne_zero hlc_ne).isUnit)).dvd_iff_dvd_left.mp hdF
    have hdR_dvd_GK : dR.map ι ∣ GK := by
      rw [hdR_map]
      exact (associated_mul_unit_right d (Polynomial.C d.leadingCoeff⁻¹)
        (Polynomial.isUnit_C.mpr (inv_ne_zero hlc_ne).isUnit)).dvd_iff_dvd_left.mp hdG
    have hdR_dvd_F : dR ∣ F := by
      have hrem_eq : (F %ₘ dR).map ι = FK - (dR.map ι) * ((F /ₘ dR).map ι) := by
        have h1 := congrArg (Polynomial.map ι) (Polynomial.modByMonic_add_div F dR)
        rw [Polynomial.map_add, Polynomial.map_mul] at h1
        exact eq_sub_of_add_eq h1
      have hrem_dvd : dR.map ι ∣ (F %ₘ dR).map ι := by
        rw [hrem_eq]; exact dvd_sub hdR_dvd_FK (dvd_mul_right _ _)
      have hrem_zero_K : (F %ₘ dR).map ι = 0 := by
        by_contra hne
        have hle := Polynomial.degree_le_of_dvd hrem_dvd hne
        have hlt : ((F %ₘ dR).map ι).degree < (dR.map ι).degree := by
          rw [Polynomial.degree_map_eq_of_injective hι, Polynomial.degree_map_eq_of_injective hι]
          exact Polynomial.degree_modByMonic_lt F hdR_monic
        exact not_lt_of_ge hle hlt
      have hrem_zero : F %ₘ dR = 0 := Polynomial.map_injective ι hι (hrem_zero_K.trans (Polynomial.map_zero ι).symm)
      exact ⟨F /ₘ dR, by simpa [hrem_zero] using (Polynomial.modByMonic_add_div F dR).symm⟩
    have hdR_dvd_G : dR ∣ G := by
      have hrem_eq : (G %ₘ dR).map ι = GK - (dR.map ι) * ((G /ₘ dR).map ι) := by
        have h1 := congrArg (Polynomial.map ι) (Polynomial.modByMonic_add_div G dR)
        rw [Polynomial.map_add, Polynomial.map_mul] at h1
        exact eq_sub_of_add_eq h1
      have hrem_dvd : dR.map ι ∣ (G %ₘ dR).map ι := by
        rw [hrem_eq]; exact dvd_sub hdR_dvd_GK (dvd_mul_right _ _)
      have hrem_zero_K : (G %ₘ dR).map ι = 0 := by
        by_contra hne
        have hle := Polynomial.degree_le_of_dvd hrem_dvd hne
        have hlt : ((G %ₘ dR).map ι).degree < (dR.map ι).degree := by
          rw [Polynomial.degree_map_eq_of_injective hι, Polynomial.degree_map_eq_of_injective hι]
          exact Polynomial.degree_modByMonic_lt G hdR_monic
        exact not_lt_of_ge hle hlt
      have hrem_zero : G %ₘ dR = 0 := Polynomial.map_injective ι hι (hrem_zero_K.trans (Polynomial.map_zero ι).symm)
      exact ⟨G /ₘ dR, by simpa [hrem_zero] using (Polynomial.modByMonic_add_div G dR).symm⟩
    have hu_dR : IsUnit dR := hrel hdR_dvd_F hdR_dvd_G
    have hu_d : IsUnit d := by
      rw [← hdR_eq]
      exact (hu_dR.map (Polynomial.mapRingHom ι)).mul (Polynomial.isUnit_C.mpr hlc_ne.isUnit)
    exact hnu hu_d
  obtain ⟨UK, VK, hUV⟩ := hcop
  -- Clear denominators of all coefficients of `UK` and `VK` into `R`:
  let S_idx := UK.support ∪ VK.support
  have hexU : ∀ k : ℕ, ∃ p : R × nonZeroDivisors R, UK.coeff k * ι p.2.1 = ι p.1 :=
    fun k => IsLocalization.surj (nonZeroDivisors R) (UK.coeff k)
  have hexV : ∀ k : ℕ, ∃ p : R × nonZeroDivisors R, VK.coeff k * ι p.2.1 = ι p.1 :=
    fun k => IsLocalization.surj (nonZeroDivisors R) (VK.coeff k)
  let D_res : R := (∏ k ∈ S_idx, (Classical.choose (hexU k)).2.1) *
    (∏ k ∈ S_idx, (Classical.choose (hexV k)).2.1)
  have hD_ne : D_res ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (Classical.choose (hexU k)).2.2)
      (Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (Classical.choose (hexV k)).2.2)
  have hU_lift : ∀ k : ℕ, ∃ a : R, ι a = ι D_res * UK.coeff k := fun k => by
    by_cases hk : k ∈ S_idx
    · let rest := (∏ j ∈ S_idx.erase k, (Classical.choose (hexU j)).2.1) *
        (∏ j ∈ S_idx, (Classical.choose (hexV j)).2.1)
      refine ⟨rest * (Classical.choose (hexU k)).1, ?_⟩
      have hD_split : D_res = rest * (Classical.choose (hexU k)).2.1 := by
        dsimp only [D_res, rest]
        have h1 := (Finset.mul_prod_erase S_idx (fun j => (Classical.choose (hexU j)).2.1) hk).symm
        rw [h1]; ring
      have h1 : ι D_res * UK.coeff k = ι rest * (UK.coeff k * ι (Classical.choose (hexU k)).2.1) := by
        rw [hD_split, map_mul]; ring
      rw [h1, Classical.choose_spec (hexU k), ← map_mul]
    · have hk0 : UK.coeff k = 0 := Polynomial.notMem_support_iff.mp fun h => hk (Finset.mem_union_left _ h)
      exact ⟨0, by rw [hk0, mul_zero, map_zero]⟩
  have hV_lift : ∀ k : ℕ, ∃ b : R, ι b = ι D_res * VK.coeff k := fun k => by
    by_cases hk : k ∈ S_idx
    · let rest := (∏ j ∈ S_idx, (Classical.choose (hexU j)).2.1) *
        (∏ j ∈ S_idx.erase k, (Classical.choose (hexV j)).2.1)
      refine ⟨rest * (Classical.choose (hexV k)).1, ?_⟩
      have hD_split : D_res = rest * (Classical.choose (hexV k)).2.1 := by
        dsimp only [D_res, rest]
        have h1 := (Finset.mul_prod_erase S_idx (fun j => (Classical.choose (hexV j)).2.1) hk).symm
        rw [h1]; ring
      have h1 : ι D_res * VK.coeff k = ι rest * (VK.coeff k * ι (Classical.choose (hexV k)).2.1) := by
        rw [hD_split, map_mul]; ring
      rw [h1, Classical.choose_spec (hexV k), ← map_mul]
    · have hk0 : VK.coeff k = 0 := Polynomial.notMem_support_iff.mp fun h => hk (Finset.mem_union_right _ h)
      exact ⟨0, by rw [hk0, mul_zero, map_zero]⟩
  let U : Polynomial R := ∑ k ∈ S_idx, Polynomial.monomial k (Classical.choose (hU_lift k))
  let V : Polynomial R := ∑ k ∈ S_idx, Polynomial.monomial k (Classical.choose (hV_lift k))
  have hU_map : U.map ι = Polynomial.C (ι D_res) * UK := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [U, poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k ∈ S_idx
    · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => (h hk).elim)]
      simp only [↓reduceIte, Classical.choose_spec (hU_lift k)]
    · rw [Finset.sum_eq_zero (fun j hj => by simp [show j ≠ k from fun h => hk (h ▸ hj)]), map_zero]
      have hk0 : UK.coeff k = 0 := Polynomial.notMem_support_iff.mp fun h => hk (Finset.mem_union_left _ h)
      rw [hk0, mul_zero]
  have hV_map : V.map ι = Polynomial.C (ι D_res) * VK := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [V, poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k ∈ S_idx
    · rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => (h hk).elim)]
      simp only [↓reduceIte, Classical.choose_spec (hV_lift k)]
    · rw [Finset.sum_eq_zero (fun j hj => by simp [show j ≠ k from fun h => hk (h ▸ hj)]), map_zero]
      have hk0 : VK.coeff k = 0 := Polynomial.notMem_support_iff.mp fun h => hk (Finset.mem_union_right _ h)
      rw [hk0, mul_zero]
  refine ⟨D_res, U, V, hD_ne, Polynomial.map_injective ι hι ?_⟩
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hU_map, hV_map]
  calc Polynomial.C (ι D_res) * UK * FK + Polynomial.C (ι D_res) * VK * GK
      = Polynomial.C (ι D_res) * (UK * FK + VK * GK) := by ring
    _ = Polynomial.C (ι D_res) := by rw [hUV, mul_one]

/-- Homogenizing a univariate polynomial `p(T) ∈ κ[T]` of degree `≤ d` into `κ[x₀,x₁,x₂,x₃]`
using `(x₂, x₃)`. -/
noncomputable def homog23 {κ : Type*} [CommRing κ] (d : ℕ) (p : Polynomial κ) : MvPolynomial (Fin 4) κ :=
  ∑ k ∈ Finset.range (d + 1), MvPolynomial.C (p.coeff k) * MvPolynomial.X 2 ^ (d - k) * MvPolynomial.X 3 ^ k

lemma homog23_add {κ : Type*} [CommRing κ] (d : ℕ) (p q : Polynomial κ) :
    homog23 d (p + q) = homog23 d p + homog23 d q := by
  simp only [homog23, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

lemma homog23_one {κ : Type*} [CommRing κ] (d : ℕ) :
    homog23 d (1 : Polynomial κ) = MvPolynomial.X 2 ^ d := by
  rw [homog23, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [Polynomial.coeff_one, hk]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ d))).elim

lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  simp [Fin.forall_fin_succ]

lemma coeff_homog23 {κ : Type*} [CommRing κ] (d : ℕ) (p : Polynomial κ) (e : Fin 4 →₀ ℕ) :
    (homog23 d p).coeff e =
      if e 0 = 0 ∧ e 1 = 0 ∧ e 2 + e 3 = d then p.coeff (e 3) else 0 := by
  rw [homog23, MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (MvPolynomial.C (p.coeff k) * (MvPolynomial.X 2 : MvPolynomial (Fin 4) κ) ^ (d - k) * MvPolynomial.X 3 ^ k).coeff e =
        if e = Finsupp.single 2 (d - k) + Finsupp.single 3 k then p.coeff k else 0 := by
    intro k _
    have hmon : MvPolynomial.C (p.coeff k) * (MvPolynomial.X 2 : MvPolynomial (Fin 4) κ) ^ (d - k) *
        MvPolynomial.X 3 ^ k = MvPolynomial.monomial (Finsupp.single 2 (d - k) + Finsupp.single 3 k) (p.coeff k) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases h : e = Finsupp.single 2 (d - k) + Finsupp.single 3 k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcond
  · rcases hcond with ⟨h0, h1, h23⟩
    have he_eq : e = Finsupp.single 2 (d - e 3) + Finsupp.single 3 (e 3) := by
      ext i; fin_cases i
      · simp [h0]
      · simp [h1]
      · simp; omega
      · simp
    rw [Finset.sum_eq_single (e 3)]
    · rw [if_pos he_eq]
    · intro k _ hkne
      split_ifs with heq
      · exfalso; apply hkne
        have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
        simp at h3; exact h3.symm
      · rfl
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    split_ifs with heq
    · exfalso; apply hcond
      have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) heq
      have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) heq
      have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
      simp at h0 h1 h2 h3
      exact ⟨h0, h1, by omega⟩
    · rfl

lemma homog23_mul {κ : Type*} [CommRing κ] {d₁ d₂ : ℕ} {p q : Polynomial κ}
    (hp : ∀ k, d₁ < k → p.coeff k = 0) (hq : ∀ k, d₂ < k → q.coeff k = 0) :
    homog23 (d₁ + d₂) (p * q) = homog23 d₁ p * homog23 d₂ q := by
  classical
  ext e
  rw [coeff_homog23, MvPolynomial.coeff_mul]
  split_ifs with hcond
  · rcases hcond with ⟨h0, h1, h23⟩
    rw [Polynomial.coeff_mul]
    let φ : ℕ × ℕ → (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) := fun ij =>
      (Finsupp.single 2 (d₁ - ij.1) + Finsupp.single 3 ij.1,
       Finsupp.single 2 (d₂ - ij.2) + Finsupp.single 3 ij.2)
    have hsum_eq : ∑ x ∈ Finset.antidiagonal (e 3), p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (e 3)).filter (fun ij => ij.1 ≤ d₁ ∧ ij.2 ≤ d₂),
          p.coeff x.1 * q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot => ?_
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      by_cases hle1 : ij.1 ≤ d₁
      · rw [hq ij.2 (hnot hij hle1), mul_zero]
      · rw [hp ij.1 (Nat.lt_of_not_le hle1), zero_mul]
    rw [hsum_eq]
    have hsum_rhs : ∑ uv ∈ Finset.antidiagonal e, (homog23 d₁ p).coeff uv.1 * (homog23 d₂ q).coeff uv.2 =
        ∑ uv ∈ (Finset.antidiagonal e).filter (fun uv =>
            (uv.1 0 = 0 ∧ uv.1 1 = 0 ∧ uv.1 2 + uv.1 3 = d₁) ∧
            (uv.2 0 = 0 ∧ uv.2 1 = 0 ∧ uv.2 2 + uv.2 3 = d₂)),
          (homog23 d₁ p).coeff uv.1 * (homog23 d₂ q).coeff uv.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun uv huv hnot => ?_
      rw [Finset.mem_filter] at hnot
      rw [coeff_homog23, coeff_homog23]
      by_cases hc1 : uv.1 0 = 0 ∧ uv.1 1 = 0 ∧ uv.1 2 + uv.1 3 = d₁
      · have hc2 : ¬ (uv.2 0 = 0 ∧ uv.2 1 = 0 ∧ uv.2 2 + uv.2 3 = d₂) := fun h => hnot ⟨huv, hc1, h⟩
        simp [hc1, hc2]
      · simp [hc1]
    rw [hsum_rhs]
    refine Finset.sum_bij (fun ij _ => φ ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      rcases hij with ⟨hij_sum, hle1, hle2⟩
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨?_, ⟨by simp [φ], by simp [φ], by simp [φ]; omega⟩,
        ⟨by simp [φ], by simp [φ], by simp [φ]; omega⟩⟩
      ext idx; fin_cases idx
      · simp [φ, h0]
      · simp [φ, h1]
      · simp [φ]; omega
      · simp [φ]; omega
    · intro ij₁ _ ij₂ _ hEq
      have h1' := congrArg (fun x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) => x.1 3) hEq
      have h2' := congrArg (fun x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) => x.2 3) hEq
      simp [φ] at h1' h2'
      exact Prod.ext h1' h2'
    · intro uv huv
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at huv
      rcases huv with ⟨hadd, ⟨hu0, hu1, hu23⟩, ⟨hv0, hv1, hv23⟩⟩
      refine ⟨(uv.1 3, uv.2 3), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_antidiagonal]
        have h3 : uv.1 3 + uv.2 3 = e 3 := by
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hadd; simpa using this
        exact ⟨h3, by omega, by omega⟩
      · apply Prod.ext
        · ext idx; fin_cases idx <;> simp [φ, hu0, hu1]; omega
        · ext idx; fin_cases idx <;> simp [φ, hv0, hv1]; omega
    · intro ij hij
      rw [Finset.mem_filter] at hij
      rcases hij with ⟨_, hle1, hle2⟩
      rw [coeff_homog23, coeff_homog23]
      simp [φ, show d₁ - ij.1 + ij.1 = d₁ by omega, show d₂ - ij.2 + ij.2 = d₂ by omega]
  · symm
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_homog23, coeff_homog23]
    split_ifs with hc1 hc2
    · exfalso; apply hcond
      have h0 : e 0 = 0 := by rw [← huv]; simp [hc1.1, hc2.1]
      have h1 : e 1 = 0 := by rw [← huv]; simp [hc1.2.1, hc2.2.1]
      have h2 : e 2 = uv.1 2 + uv.2 2 := by rw [← huv]; simp
      have h3 : e 3 = uv.1 3 + uv.2 3 := by rw [← huv]; simp
      exact ⟨h0, h1, by omega⟩
    · simp
    · simp
    · simp

lemma homog23_eval23_sub_mem {κ : Type*} [CommRing κ] {d : ℕ}
    {P : MvPolynomial (Fin 4) κ} (hP : P.IsHomogeneous d) :
    let ev23 : MvPolynomial (Fin 4) κ →+* Polynomial κ :=
      MvPolynomial.eval₂Hom Polynomial.C ![0, 0, 1, Polynomial.X]
    P - homog23 d (ev23 P) ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 4) κ)) := by
  intro ev23
  have hev_coeff : ∀ k : ℕ, (ev23 P).coeff k =
      if k ≤ d then P.coeff (Finsupp.single 2 (d - k) + Finsupp.single 3 k) else 0 := by
    intro k
    have hev_mon : ∀ (m : Fin 4 →₀ ℕ) (c : κ),
        ev23 (MvPolynomial.monomial m c) =
          if m 0 = 0 ∧ m 1 = 0 then Polynomial.monomial (m 3) c else 0 := by
      intro m c
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
        map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp only [ev23, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, one_pow, mul_one]
      by_cases hm0 : m 0 = 0
      · by_cases hm1 : m 1 = 0
        · simp [hm0, hm1, Polynomial.C_mul_X_pow_eq_monomial]
        · simp [hm0, hm1, zero_pow hm1]
      · simp [hm0, zero_pow hm0]
    conv_lhs => rw [P.as_sum, map_sum]
    rw [poly_finset_sum_coeff]
    split_ifs with hkd
    · let e₀ := Finsupp.single (2 : Fin 4) (d - k) + Finsupp.single 3 k
      by_cases he0 : e₀ ∈ P.support
      · rw [Finset.sum_eq_single e₀]
        · rw [hev_mon]; simp [e₀]
        · intro m hm hne
          rw [hev_mon]
          split_ifs with h01
          · rw [Polynomial.coeff_monomial]
            split_ifs with hk3
            · exfalso; apply hne
              have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
                have := hP (MvPolynomial.mem_support_iff.mp hm)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
                simpa using this
              ext i; fin_cases i
              · simp [e₀, h01.1]
              · simp [e₀, h01.2]
              · simp [e₀]; omega
              · simp [e₀, hk3]
            · rfl
          · simp
        · intro h; exact (h he0).elim
      · rw [MvPolynomial.notMem_support_iff.mp he0]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [hev_mon]
        split_ifs with h01
        · rw [Polynomial.coeff_monomial]
          split_ifs with hk3
          · exfalso; apply he0
            have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
              have := hP (MvPolynomial.mem_support_iff.mp hm)
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
              simpa using this
            have hmeq : m = e₀ := by
              ext i; fin_cases i
              · simp [e₀, h01.1]
              · simp [e₀, h01.2]
              · simp [e₀]; omega
              · simp [e₀, hk3]
            rwa [← hmeq]
          · rfl
        · simp
    · refine Finset.sum_eq_zero fun m hm => ?_
      rw [hev_mon]
      split_ifs with h01
      · rw [Polynomial.coeff_monomial]
        split_ifs with hk3
        · exfalso; apply hkd
          have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
            have := hP (MvPolynomial.mem_support_iff.mp hm)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
            simpa using this
          omega
        · rfl
      · simp
  rw [(P - homog23 d (ev23 P)).as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hc_ne : (P - homog23 d (ev23 P)).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hnot01 : ¬ (m 0 = 0 ∧ m 1 = 0) := by
    intro h01
    apply hc_ne
    rw [MvPolynomial.coeff_sub, coeff_homog23]
    by_cases hmd : m 2 + m 3 = d
    · simp only [h01.1, h01.2, hmd, and_self, ↓reduceIte, hev_coeff (m 3), show m 3 ≤ d by omega]
      have hmeq : Finsupp.single (2 : Fin 4) (d - m 3) + Finsupp.single 3 (m 3) = m := by
        ext i; fin_cases i <;> simp [h01.1, h01.2]; omega
      rw [hmeq, sub_self]
    · simp only [h01.1, h01.2, hmd, and_false, ↓reduceIte, sub_zero]
      by_contra hP0
      have hdeg := hP hP0
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
      simp [h01.1, h01.2] at hdeg
      exact hmd hdeg
  by_cases hm0 : m 0 = 0
  · have hm1 : 1 ≤ m 1 := by
      have : m 1 ≠ 0 := fun h => hnot01 ⟨hm0, h⟩
      omega
    have hsplit : MvPolynomial.monomial m ((P - homog23 d (ev23 P)).coeff m) =
        MvPolynomial.monomial (m - Finsupp.single 1 1) ((P - homog23 d (ev23 P)).coeff m) * MvPolynomial.X 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      have hmeq : m = m - Finsupp.single 1 1 + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp; omega
      rw [← hmeq]
    rw [hsplit]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · have hm0' : 1 ≤ m 0 := by omega
    have hsplit : MvPolynomial.monomial m ((P - homog23 d (ev23 P)).coeff m) =
        MvPolynomial.monomial (m - Finsupp.single 0 1) ((P - homog23 d (ev23 P)).coeff m) * MvPolynomial.X 0 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      have hmeq : m = m - Finsupp.single 0 1 + Finsupp.single 0 1 := by
        ext i; fin_cases i <;> simp; omega
      rw [← hmeq]
    rw [hsplit]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

lemma not_dvd_all_X_of_prime {κ : Type*} [Field κ] (P : MvPolynomial (Fin 4) κ) (hP : Prime P) :
    ∃ k : Fin 4, ¬ (P ∣ MvPolynomial.X k) := by
  by_contra hall; push Not at hall
  have hX0 : Irreducible (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) κ) := by
    have hhom := MvPolynomial.isHomogeneous_X κ (0 : Fin 4)
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h0 := congrArg (MvPolynomial.eval (0 : Fin 4 → κ)) (Classical.choose_spec (isUnit_iff_exists_inv.mp hu))
      simp at h0
    · have ha0 : a ≠ 0 := fun h => MvPolynomial.X_ne_zero (0 : Fin 4) (by rw [hab, h, zero_mul])
      have hb0 : b ≠ 0 := fun h => MvPolynomial.X_ne_zero (0 : Fin 4) (by rw [hab, h, mul_zero])
      by_cases hau : IsUnit a
      · exact Or.inl hau
      · right
        obtain ⟨da, hda1, hda2, hda_hom⟩ := isHomogeneous_of_dvd_homogeneous (MvPolynomial.X_ne_zero 0) hhom hau ⟨b, hab⟩
        have hda_eq : da = 1 := by omega
        subst hda_eq
        have hdb_hom : b.IsHomogeneous 0 :=
          isHomogeneous_of_mul_eq_homogeneous ha0 hda_hom (by rw [mul_comm, ← hab]; exact hhom) (by omega)
        have hbC : b = MvPolynomial.C (b.coeff 0) := by
          ext m; rw [MvPolynomial.coeff_C]; split_ifs with hm
          · subst hm; rfl
          · by_contra hne
            have hdeg := hdb_hom hne
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
            simp at hdeg
            exact hm (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega)
        have hbc0 : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hbC, h, map_zero])
        rw [hbC]; exact (isUnit_iff_ne_zero.mpr hbc0).map MvPolynomial.C
  obtain ⟨u, hu⟩ := hall 0
  have hu_unit : IsUnit u := (hX0.isUnit_or_isUnit hu).resolve_left hP.not_isUnit
  have hX0_dvd_P : MvPolynomial.X 0 ∣ P := ⟨hu_unit.unit⁻¹.1, by
    rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  have hX0_dvd_X1 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) κ) ∣ MvPolynomial.X 1 :=
    hX0_dvd_P.trans (hall 1)
  obtain ⟨w, hw⟩ := hX0_dvd_X1
  have hev := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hw
  simp at hev

lemma finsupp_degree_add {σ : Type*} (u v : σ →₀ ℕ) :
    (u + v).degree = u.degree + v.degree := by
  simp only [Finsupp.degree_eq_weight_one, map_add]

lemma ideal_span_deg23_homogComponent {L : Type*} [CommRing L]
    {P Q : MvPolynomial (Fin 4) L} (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 3)
    {g : MvPolynomial (Fin 4) L} (hg : g ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin 4) L)))
    (d : ℕ) :
    MvPolynomial.homogeneousComponent d g ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin 4) L)) := by
  rw [Ideal.mem_span_pair] at hg
  obtain ⟨a, b, rfl⟩ := hg
  have hcomp : MvPolynomial.homogeneousComponent d (a * P + b * Q) =
      (if 2 ≤ d then MvPolynomial.homogeneousComponent (d - 2) a * P else 0) +
      (if 3 ≤ d then MvPolynomial.homogeneousComponent (d - 3) b * Q else 0) := by
    rw [map_add]
    congr 1
    · ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hmd h2d
      · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases hP0 : P.coeff uv.2 = 0
        · simp [hP0]
        · have hdeg2 : uv.2.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hP hP0
          have htot : uv.1.degree + uv.2.degree = d := by rw [← finsupp_degree_add, huv]; exact hmd
          rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by omega)]
      · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases hP0 : P.coeff uv.2 = 0
        · simp [hP0]
        · exfalso
          have hdeg2 : uv.2.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hP hP0
          have htot : uv.1.degree + uv.2.degree = d := by rw [← finsupp_degree_add, huv]; exact hmd
          omega
      · symm
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases hP0 : P.coeff uv.2 = 0
        · simp [hP0]
        · rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with hw1
          · exfalso; apply hmd
            have hdeg2 : uv.2.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hP hP0
            have htot : uv.1.degree + uv.2.degree = m.degree := by rw [← finsupp_degree_add, huv]
            omega
          · simp
      · simp
    · ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hmd h3d
      · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases hQ0 : Q.coeff uv.2 = 0
        · simp [hQ0]
        · have hdeg3 : uv.2.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hQ hQ0
          have htot : uv.1.degree + uv.2.degree = d := by rw [← finsupp_degree_add, huv]; exact hmd
          rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by omega)]
      · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases hQ0 : Q.coeff uv.2 = 0
        · simp [hQ0]
        · exfalso
          have hdeg3 : uv.2.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hQ hQ0
          have htot : uv.1.degree + uv.2.degree = d := by rw [← finsupp_degree_add, huv]; exact hmd
          omega
      · symm
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases hQ0 : Q.coeff uv.2 = 0
        · simp [hQ0]
        · rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with hw1
          · exfalso; apply hmd
            have hdeg3 : uv.2.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hQ hQ0
            have htot : uv.1.degree + uv.2.degree = m.degree := by rw [← finsupp_degree_add, huv]
            omega
          · simp
      · simp
  rw [hcomp]
  refine Ideal.add_mem _ ?_ ?_
  · split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.zero_mem _
  · split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · exact Ideal.zero_mem _

lemma ideal_map_homogComponent {D κ : Type*} [CommRing D] [CommRing κ]
    (π : D →+* κ) (J_D : Ideal (MvPolynomial (Fin 4) D))
    (hJD_hom : ∀ g ∈ J_D, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ J_D)
    {g : MvPolynomial (Fin 4) κ} (hg : g ∈ Ideal.map (MvPolynomial.map π) J_D) :
    ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ Ideal.map (MvPolynomial.map π) J_D := by
  let I_0 := Ideal.map (MvPolynomial.map π) J_D
  change ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ I_0
  refine Submodule.span_induction ?_ (fun d => by simp)
    (fun x y _ _ hx hy d => by rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d))
    (fun r x _ hx d => ?_) hg
  · rintro _ ⟨a, ha, rfl⟩ d
    have hcomm : MvPolynomial.homogeneousComponent d (MvPolynomial.map π a) =
        MvPolynomial.map π (MvPolynomial.homogeneousComponent d a) := by
      ext m; simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [hcomm]
    exact Ideal.mem_map_of_mem (MvPolynomial.map π) (hJD_hom a ha d)
  · change MvPolynomial.homogeneousComponent d (r * x) ∈ I_0
    have hsum : MvPolynomial.homogeneousComponent d (r * x) =
        ∑ k ∈ Finset.range (d + 1),
          MvPolynomial.homogeneousComponent (d - k) r * MvPolynomial.homogeneousComponent k x := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
      split_ifs with hmd
      · rw [MvPolynomial.coeff_mul]
        simp_rw [MvPolynomial.coeff_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        have htot : uv.1.degree + uv.2.degree = d := by rw [← finsupp_degree_add, huv]; exact hmd
        rw [Finset.sum_eq_single uv.2.degree]
        · simp only [MvPolynomial.coeff_homogeneousComponent,
            show uv.1.degree = d - uv.2.degree by omega, ↓reduceIte]
        · intro k _ hkne
          simp only [MvPolynomial.coeff_homogeneousComponent,
            show uv.2.degree ≠ k from Ne.symm hkne, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · symm; refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        simp only [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with h1 h2
        · exfalso; apply hmd
          have htot : uv.1.degree + uv.2.degree = m.degree := by rw [← finsupp_degree_add, huv]
          omega
        · simp
        · simp
        · simp
    rw [hsum]
    exact Ideal.sum_mem I_0 fun k _ => Ideal.mul_mem_left I_0 _ (hx k)

lemma exists_prim_deg2_in_special_fiber
    {D L : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Algebra D L] [IsFractionRing D L]
    {F G : MvPolynomial (Fin 4) L} (hF : F.IsHomogeneous 2) (hF0 : F ≠ 0) :
    let π := IsLocalRing.residue D
    let I_L := Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))
    let J_D := I_L.comap (MvPolynomial.map (algebraMap D L))
    let I_0 := Ideal.map (MvPolynomial.map π) J_D
    ∃ F₀ : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D),
      F₀ ∈ I_0 ∧ F₀.IsHomogeneous 2 ∧ F₀ ≠ 0 := by
  classical
  intro π I_L J_D I_0
  let κ := IsLocalRing.ResidueField D
  have hexF : ∀ e : Fin 4 →₀ ℕ, ∃ p : D × nonZeroDivisors D,
      F.coeff e * algebraMap D L p.2.1 = algebraMap D L p.1 :=
    fun e => IsLocalization.surj (nonZeroDivisors D) (F.coeff e)
  let s : D := ∏ e ∈ F.support, (Classical.choose (hexF e)).2.1
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => nonZeroDivisors.ne_zero (Classical.choose (hexF e)).2.2
  have hF_lift : ∀ e ∈ F.support, ∃ a : D, algebraMap D L a = algebraMap D L s * F.coeff e := fun e he => by
    let rest := ∏ e' ∈ F.support.erase e, (Classical.choose (hexF e')).2.1
    refine ⟨rest * (Classical.choose (hexF e)).1, ?_⟩
    have hs_eq : s = rest * (Classical.choose (hexF e)).2.1 := by
      rw [mul_comm]; exact (Finset.mul_prod_erase F.support (fun e' => (Classical.choose (hexF e')).2.1) he).symm
    rw [hs_eq, map_mul, map_mul, mul_assoc, mul_comm (algebraMap D L (Classical.choose (hexF e)).2.1),
      Classical.choose_spec (hexF e)]
  let F_D : MvPolynomial (Fin 4) D := ∑ e ∈ F.support.attach,
    MvPolynomial.monomial e.1 (Classical.choose (hF_lift e.1 e.2))
  have hFD_map : MvPolynomial.map (algebraMap D L) F_D = algebraMap D L s • F := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [F_D, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ F.support
    · rw [Finset.sum_eq_single ⟨e, he⟩]
      · simp [Classical.choose_spec (hF_lift e he)]
      · intro b _ hb; simp [show b.1 ≠ e from fun h => hb (Subtype.ext h)]
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    · rw [Finset.sum_eq_zero (fun b _ => by simp [show b.1 ≠ e from fun h => he (h ▸ b.2)]), map_zero]
      rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]
  have hFD_ne : F_D ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hFD_map
    have hsL : algebraMap D L s ≠ 0 := fun h => hs0 (IsFractionRing.injective D L (h.trans (map_zero _).symm))
    exact hF0 ((smul_eq_zero.mp hFD_map.symm).resolve_left hsL)
  have hFD_hom : F_D.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => ?_
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp e.2)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hsup_ne : F_D.support.Nonempty := MvPolynomial.support_nonempty.mpr hFD_ne
  have hval : ∀ e ∈ F_D.support, ∃ (n : ℕ) (u : Dˣ), F_D.coeff e = u.1 * ϖ ^ n := fun e he => by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (MvPolynomial.mem_support_iff.mp he) hϖ
    exact ⟨n, u, by simpa [mul_comm] using hu⟩
  let valE : (Fin 4 →₀ ℕ) → ℕ := fun e => if he : e ∈ F_D.support then Classical.choose (hval e he) else 0
  let nMin := F_D.support.inf' hsup_ne valE
  obtain ⟨e₀, he₀, he₀_min⟩ := Finset.exists_mem_eq_inf' hsup_ne valE
  let F_prim : MvPolynomial (Fin 4) D := ∑ e ∈ F_D.support.attach,
    MvPolynomial.monomial e.1 ((Classical.choose (Classical.choose_spec (hval e.1 e.2))).1 *
      ϖ ^ (valE e.1 - nMin))
  have hprim_mul : ϖ ^ nMin • F_prim = F_D := by
    ext e
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [F_prim, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ F_D.support
    · rw [Finset.sum_eq_single ⟨e, he⟩]
      · simp only [↓reduceIte]
        have hle : nMin ≤ valE e := Finset.inf'_le valE he
        have hspec := Classical.choose_spec (Classical.choose_spec (hval e he))
        have hv : valE e = Classical.choose (hval e he) := dif_pos he
        have hpow : ϖ ^ nMin * ϖ ^ (valE e - nMin) = ϖ ^ Classical.choose (hval e he) := by
          rw [← pow_add, Nat.add_sub_of_le hle, hv]
        calc ϖ ^ nMin * ((Classical.choose (Classical.choose_spec (hval e he))).1 * ϖ ^ (valE e - nMin))
            = (Classical.choose (Classical.choose_spec (hval e he))).1 * (ϖ ^ nMin * ϖ ^ (valE e - nMin)) := by ring
          _ = (Classical.choose (Classical.choose_spec (hval e he))).1 * ϖ ^ Classical.choose (hval e he) := by rw [hpow]
          _ = F_D.coeff e := hspec.symm
      · intro b _ hb; simp [show b.1 ≠ e from fun h => hb (Subtype.ext h)]
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    · rw [Finset.sum_eq_zero (fun b _ => by simp [show b.1 ≠ e from fun h => he (h ▸ b.2)]), mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp he).symm
  have hprim_mem : F_prim ∈ J_D := by
    change MvPolynomial.map (algebraMap D L) F_prim ∈ I_L
    have hFD_in : MvPolynomial.map (algebraMap D L) F_D ∈ I_L := by
      rw [hFD_map]; exact Submodule.smul_mem (I_L.restrictScalars L) _ (Ideal.subset_span (Set.mem_insert _ _))
    have hsc : (algebraMap D L ϖ) ^ nMin • MvPolynomial.map (algebraMap D L) F_prim ∈ I_L := by
      have h1 := congrArg (MvPolynomial.map (algebraMap D L)) hprim_mul
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_pow, ← MvPolynomial.smul_eq_C_mul] at h1
      rwa [h1]
    have hϖL : (algebraMap D L ϖ) ^ nMin ≠ 0 :=
      pow_ne_zero nMin (fun h0 => hϖ.ne_zero (IsFractionRing.injective D L (h0.trans (map_zero _).symm)))
    have hinv := Submodule.smul_mem (I_L.restrictScalars L) ((algebraMap D L ϖ) ^ nMin)⁻¹ hsc
    rwa [smul_smul, inv_mul_cancel₀ hϖL, one_smul] at hinv
  have hprim_hom : F_prim.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => ?_
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hFD_hom (MvPolynomial.mem_support_iff.mp e.2)
  refine ⟨MvPolynomial.map π F_prim, Ideal.mem_map_of_mem (MvPolynomial.map π) hprim_mem,
    hprim_hom.map π, ?_⟩
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 4) κ => p.coeff e₀) h0
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc
  have hc_prim : F_prim.coeff e₀ = (Classical.choose (Classical.choose_spec (hval e₀ he₀))).1 := by
    simp only [F_prim, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨e₀, he₀⟩]
    · simp only [↓reduceIte, nMin, ← he₀_min, Nat.sub_self, pow_zero, mul_one]
    · intro b _ hb; simp [show b.1 ≠ e₀ from fun h => hb (Subtype.ext h)]
    · intro h; exact (h (Finset.mem_attach _ _)).elim
  rw [hc_prim] at hc
  exact ((Classical.choose (Classical.choose_spec (hval e₀ he₀))).isUnit.map π).ne_zero hc

end LineAvoidProof

end FptGlobalOneForm


