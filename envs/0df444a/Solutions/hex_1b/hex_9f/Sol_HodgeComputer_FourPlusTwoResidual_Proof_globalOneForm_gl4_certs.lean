-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_gl4_certs
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:24:17.537909+00:00
-- url     : https://prove2.me/submissions/48ffda28-e24a-48cb-8ea4-ed87057a0564

import Definitions.hex_31.hex_1b.Def_HodgeComputerFPT_GlobalOneForm_GL4Certs

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section GL4CertsProof

open FptNormContactSeed FptNormContactMap

theorem exists_artMatL_linChange (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det) :
    let ML := M.map (algebraMap K LGamma)
    let f' : Fin 4 → MvPolynomial (Fin 4) LGamma :=
      fun j => linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j))
    ∃ A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma),
      (∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j)) ∧
      (∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 = ∑ j : Fin 4, A' i j * f' j) := by
  classical
  intro ML f'
  have hML_det : IsUnit ML.det := by
    change IsUnit ((algebraMap K LGamma).mapMatrix M).det
    rw [← RingHom.map_det (algebraMap K LGamma) M]; exact hM.map (algebraMap K LGamma)
  let eqL := linChangeEquiv ML hML_det
  have hu_art : IsUnit ((r1ToLGamma.comp zPolyToR1) deltaArt) :=
    isUnit_zPolyToR1_deltaArt.map r1ToLGamma
  have hrow : ∀ i : Fin 4, ∃ r : Fin 4 → MvPolynomial (Fin 4) LGamma,
      (∀ j, (r j).IsHomogeneous (37 - degs_Art j)) ∧
      (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 = ∑ j : Fin 4, r j * f' j := by
    intro i
    obtain ⟨p, hinv, hp_hom⟩ := exists_linChangeEquiv_preimage_X_pow ML hML_det i 37
    have hdeg_e : ∀ e ∈ p.support, e 0 + e 1 + e 2 + e 3 = 37 := fun e he => by
      have h1 := hp_hom (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at h1
      simpa using h1
    let q : Fin 4 → MvPolynomial (Fin 4) LGamma := fun j =>
      ∑ e ∈ p.support.attach, MvPolynomial.C (p.coeff e.1) *
        Classical.choose (deg37_Art_of_unit (r1ToLGamma.comp zPolyToR1) hu_art e.1 (hdeg_e e.1 e.2)) j
    refine ⟨fun j => eqL (q j), fun j => ?_, ?_⟩
    · apply isHomogeneous_linChangeHom ML
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => ?_
      have hqj := (Classical.choose_spec (deg37_Art_of_unit (r1ToLGamma.comp zPolyToR1) hu_art e.1 (hdeg_e e.1 e.2))).1 j
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff e.1)).mul hqj
    · have hp_eq : p = ∑ j : Fin 4, q j * MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j) := by
        conv_lhs => rw [p.as_sum, ← Finset.sum_attach p.support]
        simp only [q, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hspec := (Classical.choose_spec (deg37_Art_of_unit (r1ToLGamma.comp zPolyToR1) hu_art e.1 (hdeg_e e.1 e.2))).2
        rw [show MvPolynomial.monomial e.1 (p.coeff e.1) = MvPolynomial.C (p.coeff e.1) * MvPolynomial.monomial e.1 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        conv_lhs => rw [hspec]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have happ := congrArg eqL hp_eq
      rw [show eqL p = (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 from hinv, map_sum] at happ
      simpa only [map_mul, eqL, linChangeEquiv, AlgEquiv.ofAlgHom_apply, f'] using happ
  refine ⟨fun i j => Classical.choose (hrow i) j, fun i j => (Classical.choose_spec (hrow i)).1 j,
    fun i => (Classical.choose_spec (hrow i)).2⟩

/-- Transformed smoothness of `C'_L = V(Q'₂, h')` under any `M ∈ GL₄(K)`:
`X_k ^ 21 ∈ Ideal.span ({Q'₂, h'} ∪ {all 2×2 Jacobian minors of (Q'₂, h')})` for every `k : Fin 4`! -/
theorem smooth_linChange_C_L (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det) (k : Fin 4) :
    let ML := M.map (algebraMap K LGamma)
    let Q2' := linChangeHom ML Q2_L
    let h' := linChangeHom ML h_L
    (MvPolynomial.X k : MvPolynomial (Fin 4) LGamma) ^ 21 ∈
      Ideal.span ({Q2', h'} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
        MvPolynomial.pderiv ab.1 Q2' * MvPolynomial.pderiv ab.2 h' -
        MvPolynomial.pderiv ab.2 Q2' * MvPolynomial.pderiv ab.1 h') := by
  classical
  intro ML Q2' h'
  have hML_det : IsUnit ML.det := by
    change IsUnit ((algebraMap K LGamma).mapMatrix M).det
    rw [← RingHom.map_det (algebraMap K LGamma) M]; exact hM.map (algebraMap K LGamma)
  let eqL := linChangeEquiv ML hML_det
  let I_sm : Ideal (MvPolynomial (Fin 4) LGamma) :=
    Ideal.span ({Q2', h'} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
      MvPolynomial.pderiv ab.1 Q2' * MvPolynomial.pderiv ab.2 h' -
      MvPolynomial.pderiv ab.2 Q2' * MvPolynomial.pderiv ab.1 h')
  have hminor_mem : ∀ a b : Fin 4,
      eqL (MvPolynomial.pderiv a Q2_L * MvPolynomial.pderiv b h_L -
        MvPolynomial.pderiv b Q2_L * MvPolynomial.pderiv a h_L) ∈ I_sm := by
    intro a b
    have hpd_inv : ∀ (c : Fin 4) (P : MvPolynomial (Fin 4) LGamma),
        eqL (MvPolynomial.pderiv c P) = ∑ r : Fin 4, MvPolynomial.C (ML⁻¹ r c) * MvPolynomial.pderiv r (eqL P) := by
      intro c P
      have h1 : P = linChangeHom ML⁻¹ (eqL P) := (eqL.symm_apply_apply P).symm
      conv_lhs => rw [h1, pderiv_linChangeHom ML⁻¹ c (eqL P)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, ← MvPolynomial.algebraMap_eq, eqL.commutes, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (ML⁻¹ r c) * eqL (eqL.symm (MvPolynomial.pderiv r (eqL P))) = _
      rw [eqL.apply_symm_apply]
    rw [map_sub, map_mul, map_mul, hpd_inv a Q2_L, hpd_inv b h_L, hpd_inv b Q2_L, hpd_inv a h_L]
    have hsum : (∑ r : Fin 4, MvPolynomial.C (ML⁻¹ r a) * MvPolynomial.pderiv r Q2') *
          (∑ s : Fin 4, MvPolynomial.C (ML⁻¹ s b) * MvPolynomial.pderiv s h') -
        (∑ r : Fin 4, MvPolynomial.C (ML⁻¹ r b) * MvPolynomial.pderiv r Q2') *
          (∑ s : Fin 4, MvPolynomial.C (ML⁻¹ s a) * MvPolynomial.pderiv s h') =
        ∑ r : Fin 4, ∑ s : Fin 4, (MvPolynomial.C (ML⁻¹ r a * ML⁻¹ s b)) *
          (MvPolynomial.pderiv r Q2' * MvPolynomial.pderiv s h' -
            MvPolynomial.pderiv s Q2' * MvPolynomial.pderiv r h') := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_mul, mul_sub]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    change (∑ r : Fin 4, MvPolynomial.C (ML⁻¹ r a) * MvPolynomial.pderiv r Q2') *
          (∑ s : Fin 4, MvPolynomial.C (ML⁻¹ s b) * MvPolynomial.pderiv s h') -
        (∑ r : Fin 4, MvPolynomial.C (ML⁻¹ r b) * MvPolynomial.pderiv r Q2') *
          (∑ s : Fin 4, MvPolynomial.C (ML⁻¹ s a) * MvPolynomial.pderiv s h') ∈ I_sm
    rw [hsum]
    refine Ideal.sum_mem I_sm fun r _ => Ideal.sum_mem I_sm fun s _ => Ideal.mul_mem_left I_sm _ ?_
    exact Ideal.subset_span (Set.mem_union_right _ ⟨(r, s), rfl⟩)
  have hQ2_map : MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (polyQ2 zVars) = Q2_L := by
    rw [map_polyQ2]; congr 1; funext j; simp [zVars, zPolyToR1, r1ToLGamma_zVarsR1]
  have hh_map : MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (polyCurveH zVars) = h_L := by
    rw [map_polyCurveH]; congr 1; funext j; simp [zVars, zPolyToR1, r1ToLGamma_zVarsR1]
  have hpderiv_map : ∀ (i : Fin 4) (P : MvPolynomial (Fin 4) ZPoly),
      MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (MvPolynomial.pderiv i P) =
        MvPolynomial.pderiv i (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) P) := fun _ _ =>
    MvPolynomial.pderiv_map.symm
  have hgen_mem : ∀ j : Fin 8, eqL (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensC0ZPoly j)) ∈ I_sm := by
    intro j
    fin_cases j
    · change eqL (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (polyQ2 zVars)) ∈ I_sm
      rw [hQ2_map]; exact Ideal.subset_span (Set.mem_union_left _ (Set.mem_insert _ _))
    · change eqL (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (polyCurveH zVars)) ∈ I_sm
      rw [hh_map]; exact Ideal.subset_span (Set.mem_union_left _ (Set.mem_insert_of_mem _ rfl))
    · simpa [gensC0ZPoly, map_sub, map_mul, hpderiv_map, hQ2_map, hh_map] using hminor_mem 0 1
    · simpa [gensC0ZPoly, map_sub, map_mul, hpderiv_map, hQ2_map, hh_map] using hminor_mem 0 2
    · simpa [gensC0ZPoly, map_sub, map_mul, hpderiv_map, hQ2_map, hh_map] using hminor_mem 0 3
    · simpa [gensC0ZPoly, map_sub, map_mul, hpderiv_map, hQ2_map, hh_map] using hminor_mem 1 2
    · simpa [gensC0ZPoly, map_sub, map_mul, hpderiv_map, hQ2_map, hh_map] using hminor_mem 1 3
    · simpa [gensC0ZPoly, map_sub, map_mul, hpderiv_map, hQ2_map, hh_map] using hminor_mem 2 3
  have hu_C0 : IsUnit ((r1ToLGamma.comp zPolyToR1) deltaC0) := isUnit_zPolyToR1_deltaC0.map r1ToLGamma
  obtain ⟨p, hXk_eq, hp_hom⟩ := exists_linChangeEquiv_preimage_X_pow ML hML_det k 21
  rw [← hXk_eq, p.as_sum, map_sum]
  refine Ideal.sum_mem I_sm fun e he => ?_
  have hdeg : e 0 + e 1 + e 2 + e 3 = 21 := by
    have := hp_hom (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
    simpa using this
  obtain ⟨q, _, hq⟩ := deg21_C0_of_unit (r1ToLGamma.comp zPolyToR1) hu_C0 e hdeg
  rw [show MvPolynomial.monomial e (p.coeff e) = MvPolynomial.C (p.coeff e) * MvPolynomial.monomial e 1 by
    rw [MvPolynomial.C_mul_monomial, mul_one], hq, map_mul, map_sum]
  refine Ideal.mul_mem_left I_sm _ (Ideal.sum_mem I_sm fun j _ => ?_)
  rw [map_mul]; exact Ideal.mul_mem_left I_sm _ (hgen_mem j)

/-- Transformed smoothness of `H' = linChangeHom M genericH` for any `M ∈ GL₄(K)`! -/
theorem smooth_linChange_H (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det) :
    ∀ k : Fin 4, ∃ N : ℕ, (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j (linChangeHom M FptSymbols.genericH)) := by
  classical
  let eqK := linChangeEquiv M hM
  let H' := linChangeHom M FptSymbols.genericH
  let I_H : Ideal (MvPolynomial (Fin 4) K) := Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H')
  have hpd_mem : ∀ j : Fin 4, eqK (MvPolynomial.pderiv j FptSymbols.genericH) ∈ I_H := by
    intro j
    have h1 : FptSymbols.genericH = linChangeHom M⁻¹ H' := (eqK.symm_apply_apply FptSymbols.genericH).symm
    have h0 : eqK (MvPolynomial.pderiv j FptSymbols.genericH) =
        ∑ r : Fin 4, MvPolynomial.C (M⁻¹ r j) * MvPolynomial.pderiv r H' := by
      conv_lhs => rw [h1, pderiv_linChangeHom M⁻¹ j H']
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, ← MvPolynomial.algebraMap_eq, eqK.commutes, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (M⁻¹ r j) * eqK (eqK.symm (MvPolynomial.pderiv r H')) = _
      rw [eqK.apply_symm_apply]
    rw [h0]
    refine Ideal.sum_mem I_H fun r _ => Ideal.mul_mem_left I_H _ (Ideal.subset_span ⟨r, rfl⟩)
  intro k
  refine ⟨65, ?_⟩
  obtain ⟨p, hXk_eq, hp_hom⟩ := exists_linChangeEquiv_preimage_X_pow M hM k 65
  rw [← hXk_eq, p.as_sum, map_sum]
  refine Ideal.sum_mem I_H fun e he => ?_
  have hdeg : e 0 + e 1 + e 2 + e 3 = 65 := by
    have := hp_hom (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
    simpa using this
  obtain ⟨q, _, hq⟩ := genericH_deg65_homog_mem e hdeg
  rw [show MvPolynomial.monomial e (p.coeff e) = MvPolynomial.C (p.coeff e) * MvPolynomial.monomial e 1 by
    rw [MvPolynomial.C_mul_monomial, mul_one], hq, map_mul, map_sum]
  refine Ideal.mul_mem_left I_H _ (Ideal.sum_mem I_H fun j _ => ?_)
  rw [map_mul]; exact Ideal.mul_mem_left I_H _ (hpd_mem j)

end GL4CertsProof

end FptGlobalOneForm

end

theorem solution : FptGlobalOneForm.GL4CertsBundle where
  exists_artMatL_linChange := FptGlobalOneForm.exists_artMatL_linChange
  smooth_linChange_C_L := FptGlobalOneForm.smooth_linChange_C_L
  smooth_linChange_H := FptGlobalOneForm.smooth_linChange_H
