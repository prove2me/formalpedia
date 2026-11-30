-- Prove2me | solution 1 for GlobalTheory.HL.EichlerParams.strong_approx_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:25:42.539681+00:00
-- url     : https://prove2.me/submissions/d7f515c3-373e-4345-8c94-9499ae58559c

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerIsometry
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfQuad
import Definitions.hex_f7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationAdditiveQuadraticExtensionStatement
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemCoord
import Definitions.hex_6a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulIntegral
import Definitions.hex_fc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianSymplecticBasisLocalExtension
import Theorems.hex_27.hex_79.Thm_GlobalTheory_HL_EichlerParams_sm_add
import Theorems.hex_f1.hex_51.Thm_GlobalTheory_HL_EichlerParams_sm_mul
import Theorems.hex_19.hex_ea.Thm_GlobalTheory_HL_EichlerParams_sm_of_eq
import Theorems.hex_d1.hex_aa.Thm_GlobalTheory_HL_EichlerParams_sm_one
import Theorems.hex_2e.hex_9f.Thm_GlobalTheory_HL_EichlerParams_mem_of_sm
import Theorems.hex_b9.hex_c5.Thm_GlobalTheory_HL_EichlerParams_exists_bound
import Theorems.hex_56.hex_36.Thm_GlobalTheory_HL_EichlerParams_local_choice
import Theorems.hex_c6.hex_6d.Thm_GlobalTheory_HL_EichlerParams_hq_swap
import Theorems.hex_4d.hex_70.Thm_GlobalTheory_HL_EichlerParams_hq_piQ
import Theorems.hex_c4.hex_fb.Thm_GlobalTheory_HL_EichlerParams_bc_piQ
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_HL_PlacesInt_integers_local
import Theorems.hex_e9.hex_59.Thm_GlobalTheory_HL_RatExt_rational_extend
import Theorems.hex_64.hex_2a.Thm_GlobalTheory_T_strong_approximation_additive_quadratic_extension
import Theorems.hex_78.hex_16.Thm_GlobalTheory_UnramOrder_algebraMap_mem_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory.HL.SAN
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.EichlerParams
namespace GlobalTheory.HL.EichlerParams
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E} (A : Places F E sig) (N r : ℕ) (Hm : Matrix (Fin N) (Fin N) E) (hH : ∀ i j, sig (Hm j i) = Hm i j) (X Y : Fin r → Fin N → E) (T : Finset (Fin r)) (hXY : ∀ a b, hq sig Hm (X a) (Y b) = if a = b then 1 else 0) (hXX : ∀ a b, hq sig Hm (X a) (X b) = 0) (hYY : ∀ a b, hq sig Hm (Y a) (Y b) = 0) (up : ∀ p, Fin N → (A.loc p).Ep) (sp : ∀ p, (A.loc p).Ep) (horth : ∀ p, ∀ a ∈ T, hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (A.bc p (X a)) = 0 ∧ hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (A.bc p (Y a)) = 0) (hs : ∀ p, sp p + (A.L p).cj (sp p) = hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (up p)) (hint : {p | ¬ ((∀ j, up p j ∈ (A.L p).O) ∧ sp p ∈ (A.L p).O)}.Finite) (d : ∀ p, ((A.loc p).Fp)ˣ) (hd : {p | ¬ ∃ u : (𝒪[(A.loc p).Fp])ˣ, ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = d p}.Finite), ∃ (u : Fin N → E) (s : E), (∀ a ∈ T, hq sig Hm u (X a) = 0 ∧ hq sig Hm u (Y a) = 0) ∧ s + sig s = hq sig Hm u u ∧ ∀ p, (∀ j, ∃ o ∈ (A.L p).O, (A.loc p).ιE (u j) - up p j = algebraMap (A.loc p).Fp (A.loc p).Ep (d p) * o) ∧ ∃ o ∈ (A.L p).O, (A.loc p).ιE s - sp p = algebraMap (A.loc p).Fp (A.loc p).Ep (d p) * o := by
  intro F E _ _ _ _ _ sig A N r Hm hH X Y T hXY hXX hYY up sp horth hs hint d hd

  let good : HeightOneSpectrum (𝓞 F) → Prop := fun p =>
    (∀ i j, (A.loc p).ιE (Hm i j) ∈ (A.L p).O) ∧ (∀ a j, (A.loc p).ιE (X a j) ∈ (A.L p).O) ∧
    (∀ a j, (A.loc p).ιE (Y a j) ∈ (A.L p).O) ∧ ((∀ j, up p j ∈ (A.L p).O) ∧ sp p ∈ (A.L p).O) ∧
    (∃ u : (𝒪[(A.loc p).Fp])ˣ, ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = d p) ∧
    (∃ u : (𝒪[(A.loc p).Fp])ˣ, ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = 2)
  have IL := GlobalTheory.HL.PlacesInt.integers_local A
  have hgood : {p | ¬ good p}.Finite := by
    have s1 : (⋃ i, ⋃ j, {p | (A.loc p).ιE (Hm i j) ∉ (A.L p).O}).Finite :=
      Set.finite_iUnion fun i => Set.finite_iUnion fun j => IL.2.1 (Hm i j)
    have s2 : (⋃ a, ⋃ j, {p | (A.loc p).ιE (X a j) ∉ (A.L p).O}).Finite :=
      Set.finite_iUnion fun a => Set.finite_iUnion fun j => IL.2.1 (X a j)
    have s3 : (⋃ a, ⋃ j, {p | (A.loc p).ιE (Y a j) ∉ (A.L p).O}).Finite :=
      Set.finite_iUnion fun a => Set.finite_iUnion fun j => IL.2.1 (Y a j)
    have s6 : {p | (A.loc p).ιE (algebraMap F E 2⁻¹) ∉ (A.L p).O}.Finite := IL.2.1 _
    refine (((((s1.union s2).union s3).union hint).union hd).union s6).subset ?_
    intro p hp
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion] at hp ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    apply hp
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    haveI := (A.loc p).char0
    rw [(A.loc p).compat, GlobalTheory.UnramOrder.algebraMap_mem_iff, map_inv₀, map_ofNat] at h6
    have h2m : (2 : (A.loc p).Fp) ∈ 𝒪[(A.loc p).Fp] := by simpa using (𝒪[(A.loc p).Fp]).natCast_mem 2
    refine ⟨Units.mkOfMulEqOne ⟨2, h2m⟩ ⟨2⁻¹, h6⟩ (Subtype.ext ?_), rfl⟩
    change (2 : (A.loc p).Fp) * 2⁻¹ = 1
    exact mul_inv_cancel₀ two_ne_zero

  have hE : ∀ p, ∃ e ∈ 𝒪[(A.loc p).Fp], e ≠ 0 ∧ (∀ i j, Sm (A.L p) e⁻¹ ((A.loc p).ιE (Hm i j))) ∧
      (∀ a j, Sm (A.L p) e⁻¹ ((A.loc p).ιE (X a j))) ∧ (∀ a j, Sm (A.L p) e⁻¹ ((A.loc p).ιE (Y a j))) ∧
      (∀ j, Sm (A.L p) e⁻¹ (up p j)) ∧ (good p → e = 1) := by
    intro p
    by_cases hg : good p
    · refine ⟨1, (𝒪[(A.loc p).Fp]).one_mem, one_ne_zero, ?_, ?_, ?_, ?_, fun _ => rfl⟩
      · intro i j; rw [inv_one]; exact (sm_one _).2 (hg.1 i j)
      · intro a j; rw [inv_one]; exact (sm_one _).2 (hg.2.1 a j)
      · intro a j; rw [inv_one]; exact (sm_one _).2 (hg.2.2.1 a j)
      · intro j; rw [inv_one]; exact (sm_one _).2 (hg.2.2.2.1.1 j)
    · obtain ⟨e, he, he0, h⟩ := exists_bound (A.L p)
        (Sum.elim (fun ij : Fin N × Fin N => (A.loc p).ιE (Hm ij.1 ij.2))
          (Sum.elim (fun aj : Fin r × Fin N => (A.loc p).ιE (X aj.1 aj.2))
            (Sum.elim (fun aj : Fin r × Fin N => (A.loc p).ιE (Y aj.1 aj.2)) (fun j => up p j))))
      exact ⟨e, he, he0, fun i j => h (Sum.inl (i, j)), fun a j => h (Sum.inr (Sum.inl (a, j))),
        fun a j => h (Sum.inr (Sum.inr (Sum.inl (a, j)))), fun j => h (Sum.inr (Sum.inr (Sum.inr j))),
        fun h' => absurd h' hg⟩
  choose e he he0 bH bX bY bu he1 using hE

  have hD : ∀ p, ∃ d' ∈ 𝒪[(A.loc p).Fp], d' ≠ 0 ∧ (∃ k ∈ 𝒪[(A.loc p).Fp], d' = d p * k) ∧
      (good p → d' = d p) := by
    intro p
    by_cases h : ((d p : (A.loc p).Fp)) ∈ 𝒪[(A.loc p).Fp]
    · exact ⟨d p, h, Units.ne_zero _, ⟨1, (𝒪[(A.loc p).Fp]).one_mem, (mul_one _).symm⟩, fun _ => rfl⟩
    · have hi : ((d p : (A.loc p).Fp))⁻¹ ∈ 𝒪[(A.loc p).Fp] :=
        ((ValuativeRel.valuation (A.loc p).Fp).valuationSubring.mem_or_inv_mem _).resolve_left h
      refine ⟨1, (𝒪[(A.loc p).Fp]).one_mem, one_ne_zero, ⟨_, hi, (mul_inv_cancel₀ (Units.ne_zero _)).symm⟩,
        fun hg => absurd ?_ h⟩
      obtain ⟨u, hu⟩ := hg.2.2.2.2.1
      rw [← hu]; exact u.1.2
  choose d' hd' hd'0 hdk hd'1 using hD
  have h2O : ∀ p, (2 : (A.loc p).Fp) ∈ 𝒪[(A.loc p).Fp] := fun p => by
    simpa using (𝒪[(A.loc p).Fp]).natCast_mem 2
  have hne : ∀ p, (2 * d' p * e p ^ 5 : (A.loc p).Fp) ≠ 0 := fun p => by
    haveI := (A.loc p).char0
    exact mul_ne_zero (mul_ne_zero two_ne_zero (hd'0 p)) (pow_ne_zero 5 (he0 p))
  let δ : ∀ p, ((A.loc p).Fp)ˣ := fun p => Units.mk0 _ (hne p)
  have hδ : {p | ¬ ∃ u : (𝒪[(A.loc p).Fp])ˣ, ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = δ p}.Finite := by
    refine hgood.subset fun p hp hg => hp ?_
    obtain ⟨ud, hud⟩ := hg.2.2.2.2.1
    obtain ⟨u2, hu2⟩ := hg.2.2.2.2.2
    refine ⟨u2 * ud, ?_⟩
    simp only [δ, Units.val_mk0, he1 p hg, hd'1 p hg, one_pow, mul_one, Units.val_mul,
      MulMemClass.coe_mul, hu2, hud]

  have AP := GlobalTheory.T.strong_approximation_additive_quadratic_extension A δ hδ
  choose w hw using fun j => AP.2.1 (fun p => up p j) (hint.subset fun p hp h => hp (h.1 j))
  have hv : ∀ p j, Sm (A.L p) (2 * d' p * e p ^ 5) (A.bc p w j - up p j) := fun p j => hw j p
  set u := piQ sig Hm X Y T w with hu
  have LC : ∀ p, _ := fun p => local_choice (A.L p) (Hm.map (A.loc p).ιE) (fun a => A.bc p (X a))
    (fun a => A.bc p (Y a)) T (up p) (horth p) (he p) (he0 p) (hd' p) (bH p) (bX p) (bY p) (bu p)
    (A.bc p w) (hv p)
  have LC' : ∀ p, (∀ j, Sm (A.L p) (2 * d' p) (A.bc p u j - up p j)) ∧
      Sm (A.L p) (2 * d' p) (hf (A.L p) (Hm.map (A.loc p).ιE) (A.bc p u) (A.bc p u) -
        hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (up p)) := fun p => by
    rw [hu, bc_piQ]; exact LC p

  have hYX : ∀ a b, hq sig Hm (Y a) (X b) = if b = a then 1 else 0 := by
    intro a b; rw [← hq_swap A Hm hH, hXY]; split_ifs <;> simp
  have horthu : ∀ a ∈ T, hq sig Hm u (X a) = 0 ∧ hq sig Hm u (Y a) = 0 := by
    intro b hb
    rw [hu, hq_piQ, hq_piQ]
    constructor
    · simp [hXX, hYX, hb]
    · simp [hXY, hYY, hb]

  set t := hq sig Hm u u with ht
  have hιt : ∀ p, (A.loc p).ιE t = hf (A.L p) (Hm.map (A.loc p).ιE) (A.bc p u) (A.bc p u) :=
    fun p => ((GlobalTheory.HL.RatExt.rational_extend A N p).2.2.2.2.1 Hm u u).symm
  let y : ∀ p, (A.loc p).Ep := fun p => sp p + algebraMap (A.loc p).Fp (A.loc p).Ep 2⁻¹ *
    ((A.loc p).ιE t - hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (up p))
  have hyd : ∀ p, Sm (A.L p) (d p) (y p - sp p) := by
    intro p
    haveI := (A.loc p).char0
    have h1 : Sm (A.L p) (2⁻¹ : (A.loc p).Fp) (algebraMap (A.loc p).Fp (A.loc p).Ep 2⁻¹) :=
      ⟨1, (A.L p).O.one_mem, (mul_one _).symm⟩
    have h2 := sm_mul (A.L p) h1 (LC' p).2
    rw [← hιt p] at h2
    have e : y p - sp p = algebraMap (A.loc p).Fp (A.loc p).Ep 2⁻¹ *
        ((A.loc p).ιE t - hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (up p)) := by simp [y]
    rw [e]
    obtain ⟨k, hk, hk'⟩ := hdk p
    exact sm_of_eq (A.L p) h2 (by rw [hk']; field_simp) hk
  have hyO : {p | y p ∉ (A.L p).O}.Finite := by
    refine hgood.subset fun p hp hg => hp ?_
    have e : y p = sp p + (y p - sp p) := by ring
    obtain ⟨ud, hud⟩ := hg.2.2.2.2.1
    have hdO : ((d p : (A.loc p).Fp)) ∈ 𝒪[(A.loc p).Fp] := by rw [← hud]; exact ud.1.2
    rw [e]
    exact (A.L p).O.add_mem hg.2.2.2.1.2 (mem_of_sm (A.L p) (hyd p) hdO)
  have hytr : ∀ p, y p + (A.L p).cj (y p) = (A.loc p).ιE t := by
    intro p
    haveI := (A.loc p).char0
    have hcH : (A.L p).cj (hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (up p)) =
        hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (up p) := by
      rw [← hs p, map_add, (A.L p).cj_cj, add_comm]
    have hct : (A.L p).cj ((A.loc p).ιE t) = (A.loc p).ιE t := by
      rw [A.L_cj, (A.loc p).cj_ιE, ht, hq_swap A Hm hH]
    have h2 : algebraMap (A.loc p).Fp (A.loc p).Ep 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap (A.loc p).Fp (A.loc p).Ep) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero,
        map_one]
    simp only [y, map_add, map_mul, map_sub, AlgEquiv.commutes, hcH, hct]
    linear_combination ((A.loc p).ιE t - hf (A.L p) (Hm.map (A.loc p).ιE) (up p) (up p)) * h2 + hs p
  obtain ⟨s, hs1, hs2⟩ := (GlobalTheory.T.strong_approximation_additive_quadratic_extension A d hd).2.2 t y hyO hytr
  refine ⟨u, s, horthu, hs1, fun p => ⟨fun j => ?_, ?_⟩⟩
  · obtain ⟨k, hk, hk'⟩ := hdk p
    exact sm_of_eq (A.L p) ((LC' p).1 j) (by rw [hk']; ring) ((𝒪[(A.loc p).Fp]).mul_mem (h2O p) hk)
  · have h1 : Sm (A.L p) ((d p : (A.loc p).Fp)) ((A.loc p).ιE s - y p) := hs2 p
    have e : (A.loc p).ιE s - sp p = ((A.loc p).ιE s - y p) + (y p - sp p) := by ring
    rw [e]
    exact sm_add (A.L p) h1 (hyd p)
end GlobalTheory.HL.EichlerParams
