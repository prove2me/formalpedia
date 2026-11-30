-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_proof_2078caeb67c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:24.510754+00:00
-- url     : https://prove2.me/submissions/29415725-1e09-4035-8afd-e7c8ab033558

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Theorems.hex_5f.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_coeff_eval__C_mul_X_fst_39b680f3c55e
import Theorems.hex_d9.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__mul_fst_of_homog_ba674e59534a
import Theorems.hex_2c.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_component_liftForm_2eeb8a64163f
import Theorems.hex_bc.hex_19.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingMem_algebraMap_mk_ne_zero_c9b8b026c1a2
import Theorems.hex_d7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomogIdeal_blowUpOf_82c52e9c4e5f
import Theorems.hex_ca.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftForm_0010deaac07c
import Theorems.hex_d6.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_powMonomial_71414389f897


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
set_option maxHeartbeats 1600000
open BlowUpOverLocInChart
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace BlowUpOverLocInChart
theorem _root_.solution : BlowUpOverLocInChart.Statement.{u} := by
  intro R _ K _ _ ι J P W _ hPh hW hPW hrel N u hu j huj
  set L := FractionRing (MRing ι R ⧸ P)
  let ev : MRing ι R →+* L := (algebraMap (MRing ι R ⧸ P) L).comp (Ideal.Quotient.mk P)
  have hev : ∀ g, ev g = algebraMap (MRing ι R ⧸ P) L (Ideal.Quotient.mk P g) := fun _ => rfl
  have hne : ∀ g, g ∉ W → ev g ≠ 0 := fun g hg =>
    HomLocRingMem.algebraMap_mk_ne_zero P (fun h => hg (hPW h))
  obtain ⟨Cr, hCr⟩ : ∃ Cr : Subring L, Cr = Subring.closure ((homLocRing P W : Set L) ∪ Set.range fun k =>
      algebraMap (MRing ι R ⧸ P) L (Ideal.Quotient.mk P (u k)) /
        algebraMap (MRing ι R ⧸ P) L (Ideal.Quotient.mk P (u j))) := ⟨_, rfl⟩
  rw [← hCr]
  have hgen : ∀ (c : K → ℕ) (x y : MRing ι R), IsMultiHomog x c → IsMultiHomog y c → y ∉ W →
      ev x / ev y ∈ Cr := fun c x y hx hy hyW => by
    rw [hCr]
    exact Subring.subset_closure (Or.inl (Subring.subset_closure ⟨c, x, y, hx, hy, hyW, rfl⟩))
  have hrange : ∀ l, ev (u l) / ev (u j) ∈ Cr := fun l => by
    rw [hCr]
    exact Subring.subset_closure (Or.inr ⟨l, rfl⟩)
  clear hCr
  have h1W : (1 : MRing ι R) ∉ W := fun h => hW.ne_top ((Ideal.eq_top_iff_one W).mpr h)
  intro f hf
  by_contra hfC

  let 𝔇 : Ideal Cr :=
    { carrier := {d | (d : L) * f ∈ Cr}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Subring.coe_add, add_mul] at ha hb ⊢
        exact Cr.add_mem ha hb
      zero_mem' := by
        simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, zero_mul]
        exact Cr.zero_mem
      smul_mem' := by
        intro c d hd
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul, mul_assoc] at hd ⊢
        exact Cr.mul_mem c.2 hd }
  have h𝔇 : 𝔇 ≠ ⊤ := by
    intro h
    have h1 : (1 : Cr) ∈ 𝔇 := by rw [h]; trivial
    have h2 : ((1 : Cr) : L) * f ∈ Cr := h1
    rw [OneMemClass.coe_one, one_mul] at h2
    exact hfC h2
  obtain ⟨𝔮, h𝔮, h𝔇𝔮⟩ := Ideal.exists_le_maximal 𝔇 h𝔇
  have h𝔮p : 𝔮.IsPrime := h𝔮.isPrime
  have h0mem : (0 : Cr) ∈ 𝔮 := 𝔮.zero_mem

  choose i hi using hrel
  have hXne : ∀ k, ev (X ⟨k, i k⟩) ≠ 0 := fun k => hne _ (hi k)
  have hune : ev (u j) ≠ 0 := HomLocRingMem.algebraMap_mk_ne_zero P huj
  let Dinv : Option K → L := fun o => Option.elim o (ev (u j))⁻¹ fun k => (ev (X ⟨k, i k⟩))⁻¹
  let x : (Σ o, extIdx ι J o) → L := fun v => ev (blowUpAtOne u v)
  let aL : (Σ o, extIdx ι J o) → L := fun v => x v * Dinv v.1
  have haL : ∀ v, aL v ∈ Cr := by
    rintro ⟨o, l⟩
    cases o with
    | none =>
      simpa [aL, x, Dinv, blowUpAtOne, div_eq_mul_inv] using hrange l
    | some k =>
      have h := hgen (blockWeight ι ⟨k, l⟩) (X ⟨k, l⟩) (X ⟨k, i k⟩) (isWeightedHomogeneous_X R _ _)
        (isWeightedHomogeneous_X R _ _) (hi k)
      simpa [aL, x, Dinv, blowUpAtOne, div_eq_mul_inv] using h
  obtain ⟨aC, haC⟩ : ∃ aC : (Σ o, extIdx ι J o) → Cr, ∀ v, (aC v : L) = aL v := ⟨fun v => ⟨aL v, haL v⟩, fun _ => rfl⟩
  have hcst : ∀ r : R, ev (C r) ∈ Cr := fun r => by
    have h := hgen 0 (C r) 1 (isWeightedHomogeneous_C _ _) (isWeightedHomogeneous_one _ _) h1W
    simpa using h
  obtain ⟨fC, hfCv⟩ : ∃ fC : R →+* Cr, ∀ r, (fC r : L) = ev (C r) :=
    ⟨(ev.comp C).codRestrict Cr hcst, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial (Σ o, extIdx ι J o) R →+* MvPolynomial (Option K) Cr,
      ψ = eval₂Hom (C.comp fC) fun v => C (aC v) * X v.1 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Ideal (MRing (extIdx ι J) R),
      Q = RingHom.ker ((MvPolynomial.map (Ideal.Quotient.mk 𝔮)).comp ψ) := ⟨_, rfl⟩
  have memQ : ∀ F, F ∈ Q ↔ ∀ e : Option K →₀ ℕ,
      eval₂ fC aC (weightedHomogeneousComponent (blockWeight (extIdx ι J)) ⇑e F) ∈ 𝔮 := by
    intro F
    simp only [hQdef, hψ, RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.ext_iff, coeff_map, coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem, coe_eval₂Hom, coeff_eval₂_C_mul_X_fst]

  have hσ : ∀ F, eval₂ (ev.comp C) x F = algebraMap (MRing ι R ⧸ P) L (blowUpEval P u F) := by
    intro F
    have h : (eval₂Hom (ev.comp C) x : MRing (extIdx ι J) R →+* L) =
        (algebraMap (MRing ι R ⧸ P) L).comp (blowUpEval P u) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ev, blowUpEval]
        try rfl
      · rintro ⟨o, l⟩
        cases o <;> simp [x, ev, blowUpEval, blowUpAtOne, blowUpSubst]
    exact DFunLike.congr_fun h F
  have hval : ∀ (F : MRing (extIdx ι J) R) (b : Option K → ℕ), IsMultiHomog F b →
      ((eval₂ fC aC F : Cr) : L) = algebraMap (MRing ι R ⧸ P) L (blowUpEval P u F) * ∏ o, Dinv o ^ b o := by
    intro F b hF
    have e1 : ((eval₂ fC aC F : Cr) : L) = eval₂ (ev.comp C) aL F := by
      have h := eval₂_comp_left Cr.subtype fC aC F
      rw [Subring.coe_subtype] at h
      rw [h]
      congr 1
      · ext r
        simp [hfCv]
      · funext v
        simp [haC]
    rw [e1, eval₂_mul_fst_of_homog (ev.comp C) x Dinv hF, hσ]
  have hcomp : ∀ (F : MRing (extIdx ι J) R) (b : Option K → ℕ) (e : Option K →₀ ℕ), IsMultiHomog F b →
      eval₂ fC aC F ∈ 𝔮 → eval₂ fC aC (weightedHomogeneousComponent (blockWeight (extIdx ι J)) ⇑e F) ∈ 𝔮 := by
    intro F b e hF h
    rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr hF)]
    split_ifs
    · exact h
    · rw [eval₂_zero]
      exact 𝔮.zero_mem

  have hQp : Q.IsPrime := hQdef ▸ RingHom.ker_isPrime _
  have hQh : IsMultiHomogIdeal Q := by
    intro F hF b
    rw [memQ] at hF ⊢
    intro e
    refine hcomp _ b e (weightedHomogeneousComponent_isWeightedHomogeneous _ _) ?_
    have := hF (Finsupp.equivFunOnFinite.symm b)
    rwa [Finsupp.coe_equivFunOnFinite_symm] at this
  have hQr : IsRelevant Q := by
    have hXnot : ∀ (o : Option K) (l : extIdx ι J o), aL ⟨o, l⟩ = 1 → (X ⟨o, l⟩ : MRing (extIdx ι J) R) ∉ Q := by
      intro o l h1 hmem
      rw [hQdef, RingHom.mem_ker, RingHom.comp_apply] at hmem
      simp only [hψ, coe_eval₂Hom, eval₂_X, map_mul, map_C, map_X] at hmem
      have h2 := congrArg (coeff (Finsupp.single o 1)) hmem
      simp only [coeff_C_mul, coeff_X, coeff_X', if_true, mul_one, coeff_zero] at h2
      rw [Ideal.Quotient.eq_zero_iff_mem] at h2
      have h1' : aC ⟨o, l⟩ = 1 := Subtype.ext (by rw [haC]; exact h1)
      rw [h1'] at h2
      exact h𝔮.ne_top ((Ideal.eq_top_iff_one _).mpr h2)
    intro o
    cases o with
    | none =>
      refine ⟨j, hXnot none j ?_⟩
      simp only [aL, x, Dinv, blowUpAtOne, Option.elim]
      exact mul_inv_cancel₀ hune
    | some k =>
      refine ⟨i k, hXnot (some k) (i k) ?_⟩
      simp only [aL, x, Dinv, blowUpAtOne, Option.elim]
      exact mul_inv_cancel₀ (hXne k)
  have hQb : blowUpOf P u ≤ Q := by
    intro F hF
    rw [memQ]
    intro e
    have hFe := isMultiHomogIdeal_blowUpOf hPh N u hu F hF ⇑e
    have h0 : eval₂ fC aC (weightedHomogeneousComponent (blockWeight (extIdx ι J)) ⇑e F) = 0 := by
      apply Subtype.ext
      rw [hval _ _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)]
      have hz : blowUpEval P u (weightedHomogeneousComponent (blockWeight (extIdx ι J)) ⇑e F) = 0 := by
        rw [blowUpOf, RingHom.mem_ker] at hFe
        show Polynomial.eval 1 (aeval (blowUpSubst P u) _) = 0
        rw [hFe, Polynomial.eval_zero]
      rw [hz, map_zero, zero_mul, ZeroMemClass.coe_zero]
    rw [h0]
    exact h0mem
  have hQW : Q.comap (liftForm (ι := ι) (J := J) (R := R)) ≤ W := by
    intro g hg
    rw [Ideal.mem_comap] at hg
    by_contra hgW
    obtain ⟨c, hc⟩ : ∃ c, weightedHomogeneousComponent (blockWeight ι) c g ∉ W := by
      by_contra hall
      push_neg at hall
      apply hgW
      rw [← sum_weightedHomogeneousComponent (blockWeight ι) g,
        finsum_eq_sum _ (weightedHomogeneousComponent_finsupp g)]
      exact Ideal.sum_mem _ fun c _ => hall c
    have hmem := (memQ _).mp hg (Finsupp.equivFunOnFinite.symm (liftMDeg c))
    rw [Finsupp.coe_equivFunOnFinite_symm, component_liftForm] at hmem
    set gc := weightedHomogeneousComponent (blockWeight ι) c g with hgc_def
    have hgc : IsMultiHomog gc c := weightedHomogeneousComponent_isWeightedHomogeneous _ _
    have hmW : (powMonomial c i : MRing ι R) ∉ W := fun h =>
      (W.primeCompl.prod_mem fun k _ => W.primeCompl.pow_mem (hi k) _) h
    have hinv := hgen c _ _ (isMultiHomog_powMonomial c i) hgc hc
    have hv := hval _ _ (isMultiHomog_liftForm (J := J) hgc)
    rw [blowUpEval_liftForm, Fintype.prod_option] at hv
    have hpm : ev (powMonomial c i) = ∏ k, ev (X ⟨k, i k⟩) ^ c k := by
      simp [powMonomial, map_prod, map_pow]
    have hunit : eval₂ fC aC (liftForm gc) * ⟨_, hinv⟩ = 1 := by
      apply Subtype.ext
      rw [Subring.coe_mul, hv]
      simp only [Dinv, liftMDeg, Option.elim, pow_zero, one_mul, inv_pow, Finset.prod_inv_distrib,
        OneMemClass.coe_one]
      rw [hpm, ← hev]
      have h1 : ev gc ≠ 0 := hne _ hc
      have h2 : ∏ k, ev (X ⟨k, i k⟩) ^ c k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hXne k)
      calc _ = (ev gc * (ev gc)⁻¹) * ((∏ k, ev (X ⟨k, i k⟩) ^ c k) * (∏ k, ev (X ⟨k, i k⟩) ^ c k)⁻¹) := by
            ring
        _ = 1 := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, one_mul]
    exact h𝔮.ne_top ((Ideal.eq_top_iff_one _).mpr (hunit ▸ 𝔮.mul_mem_right _ hmem))

  have hfQ : f ∈ blowUpLocRing P u Q := by
    have h := hf
    simp only [blowUpOverLoc, Subring.mem_iInf] at h
    exact h Q ⟨hQp, hQh, hQr, hQb, hQW⟩

  have key : ∀ z ∈ blowUpLocRing P u Q, ∃ d : Cr, d ∉ 𝔮 ∧ (d : L) * z ∈ Cr := by
    intro z hz
    refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨b, F, G, hF, hG, hGQ, rfl⟩
      have hd : eval₂ fC aC G ∉ 𝔮 := fun h => hGQ ((memQ G).mpr fun e => hcomp G b e hG h)
      refine ⟨eval₂ fC aC G, hd, ?_⟩
      have hG0 : algebraMap (MRing ι R ⧸ P) L (blowUpEval P u G) ≠ 0 := by
        intro h0
        apply hd
        have : eval₂ fC aC G = 0 := Subtype.ext (by rw [hval G b hG, h0, zero_mul, ZeroMemClass.coe_zero])
        rw [this]
        exact 𝔮.zero_mem
      have e2 : ((eval₂ fC aC G : Cr) : L) *
          (algebraMap (MRing ι R ⧸ P) L (blowUpEval P u F) / algebraMap (MRing ι R ⧸ P) L (blowUpEval P u G)) =
          ((eval₂ fC aC F : Cr) : L) := by
        rw [hval G b hG, hval F b hF]
        generalize algebraMap (MRing ι R ⧸ P) L (blowUpEval P u G) = g at hG0 ⊢
        calc _ = algebraMap (MRing ι R ⧸ P) L (blowUpEval P u F) * (∏ o, Dinv o ^ b o) * (g * g⁻¹) := by
              ring
          _ = _ := by rw [mul_inv_cancel₀ hG0, mul_one]
      rw [e2]
      exact (eval₂ fC aC F).2
    · exact ⟨1, fun h => h𝔮.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using Cr.zero_mem⟩
    · exact ⟨1, fun h => h𝔮.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using Cr.one_mem⟩
    · rintro a b - - ⟨d₁, h₁, e₁⟩ ⟨d₂, h₂, e₂⟩
      refine ⟨d₁ * d₂, fun h => (h𝔮p.mem_or_mem h).elim h₁ h₂, ?_⟩
      have : ((d₁ * d₂ : Cr) : L) * (a + b) = (d₂ : L) * ((d₁ : L) * a) + (d₁ : L) * ((d₂ : L) * b) := by
        push_cast
        ring
      rw [this]
      exact Cr.add_mem (Cr.mul_mem d₂.2 e₁) (Cr.mul_mem d₁.2 e₂)
    · rintro a - ⟨d, h, e⟩
      exact ⟨d, h, by rw [mul_neg]; exact Cr.neg_mem e⟩
    · rintro a b - - ⟨d₁, h₁, e₁⟩ ⟨d₂, h₂, e₂⟩
      refine ⟨d₁ * d₂, fun h => (h𝔮p.mem_or_mem h).elim h₁ h₂, ?_⟩
      have : ((d₁ * d₂ : Cr) : L) * (a * b) = ((d₁ : L) * a) * ((d₂ : L) * b) := by
        push_cast
        ring
      rw [this]
      exact Cr.mul_mem e₁ e₂
  obtain ⟨d, hd, hdf⟩ := key f hfQ
  exact hd (h𝔇𝔮 hdf)
end BlowUpOverLocInChart
end GroundTheory.Heights₂.Heights.NumbersDVR
