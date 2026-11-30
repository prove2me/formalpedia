-- Prove2me | solution 1 for UpperTheory.V.Fr.l53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:18.345248+00:00
-- url     : https://prove2.me/submissions/c8dbacea-c4e1-4cdd-8655-0398509a0fd6

import Definitions.hex_82.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerConeMap
import Definitions.hex_de.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsFrobeniusCorner
import Definitions.hex_a4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerUnits
import Definitions.hex_22.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerMemCone
import Definitions.hex_03.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerMonomial
import Definitions.hex_29.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerMiddleMem
import Definitions.hex_a4.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerMaximalIdealLe
import Definitions.hex_1c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgVring
import Definitions.hex_70.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ArtinRees
import Definitions.hex_9b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CoB
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_72.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_QuotientHomNonvanishingBound
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_55.hex_6e.Thm_UpperTheory_V_Alg_co_quot
import Theorems.hex_30.hex_e8.Thm_UpperTheory_V_Fr_NRep_map_map
import Theorems.hex_86.hex_86.Thm_UpperTheory_V_Fr_alg
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e9.hex_78.Thm_UpperTheory_V_Fr_co_B
import Theorems.hex_3f.hex_19.Thm_UpperTheory_V_Fr_cone_u
import Theorems.hex_99.hex_e1.Thm_UpperTheory_V_Fr_cor_one
import Theorems.hex_21.hex_03.Thm_UpperTheory_V_Fr_cor_zero
import Theorems.hex_cb.hex_9f.Thm_UpperTheory_V_Fr_exists_frobenius_corner
import Theorems.hex_80.hex_98.Thm_UpperTheory_V_Fr_frobenius_corner_cone_map
import Theorems.hex_df.hex_8f.Thm_UpperTheory_V_Fr_frobenius_corner_maximalIdeal_le
import Theorems.hex_7f.hex_df.Thm_UpperTheory_V_Fr_frobenius_corner_mem_cone
import Theorems.hex_78.hex_1f.Thm_UpperTheory_V_Fr_frobenius_corner_middle_mem
import Theorems.hex_25.hex_a8.Thm_UpperTheory_V_Fr_frobenius_corner_monomial
import Theorems.hex_92.hex_d1.Thm_UpperTheory_V_Fr_frobenius_corner_units
import Theorems.hex_a5.hex_6a.Thm_UpperTheory_V_Fr_mid_mul
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.Fr.cor_one
attribute [local simp] UpperTheory.V.Fr.cor_zero
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
private theorem finite_lambda_surjective_injective_lift :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ (S₂ : Space O F 2) (S₃ : Space O F 3) (I₂ : Ideal S₂.B), S₂.FinLam I₂ → ∀ (C : Type) [CommRing C] [Algebra O C] (K : Type) [CommRing K] [Algebra O K] (p : S₃.B →ₐ[O] C) (q : S₃.A →ₐ[O] K) (j : C →ₐ[O] K), Function.Surjective p → Function.Injective j → (∀ b, q (S₃.inc b) = j (p b)) → ∀ (σ : NRep F 2 K) (ξ : S₂.A →ₐ[O] K) (β : S₂.B →ₐ[O] C), IsCorner (S₃.u.map (q : S₃.A →+* K)) σ → S₂.u.map (ξ : S₂.A →+* K) = σ → (∀ b, ξ (S₂.inc b) = j (β b)) → S₃.FinLam ((I₂.map β).comap p) := by
  intro l _ O _ _ _ _ F C₀ hF S₂ S₃ I₂ hI₂ C _ _ K _ _ p q j hp hj hpq σ ξ β hc hσ hβ
  subst hσ
  obtain ⟨hco₂, hm₂⟩ := co_B hF (Or.inl rfl) S₂
  have hI₂' : S₂.mB ≤ (I₂ ⊔ S₂.lamId).radical := hI₂
  show S₃.mB ≤ ((I₂.map β).comap p ⊔ S₃.lamId).radical
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro P ⟨hJP, hPp⟩
  have hker : ∀ y, p y = 0 → y ∈ P := by
    intro y hy
    apply hJP
    apply Ideal.mem_sup_left
    rw [Ideal.mem_comap, hy]
    exact zero_mem _
  have hPc : (P.map p).comap p = P := by
    rw [Ideal.comap_map_of_surjective _ hp]
    refine sup_eq_left.mpr ?_
    intro y hy
    exact hker y (by simpa using hy)
  have hpull : ∀ y, p y ∈ P.map p → y ∈ P := by
    intro y hy
    rw [← hPc]
    exact hy
  have hlam : S₃.lamId ≤ P := le_sup_right.trans hJP
  have hqeq : ∀ y y' : S₃.B, q (S₃.inc y) = q (S₃.inc y') → y - y' ∈ P := by
    intro y y' h
    rw [hpq, hpq] at h
    exact hker _ (by rw [map_sub, hj h, sub_self])
  have hψ : ∀ v i g, β (S₂.ψB v i g) = p (S₃.ψB v (cor i) g) := by
    intro v i g
    apply hj
    rw [← hβ, ← hpq]
    exact congrArg (fun u : Kˣ => (u : K)) (hc.ψ v i g)
  have hIP : I₂.map β ≤ P.map p := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    obtain ⟨y, hy⟩ := hp (β b)
    rw [Ideal.mem_comap, ← hy]
    apply Ideal.mem_map_of_mem
    apply hJP
    apply Ideal.mem_sup_left
    rw [Ideal.mem_comap, hy]
    exact Ideal.mem_map_of_mem _ hb
  haveI : (P.map p).IsPrime := Ideal.map_isPrime_of_surjective hp (fun y hy => hker y hy)
  have hQ : S₂.mB ≤ (P.map p).comap β := by
    refine hI₂'.trans ((Ideal.radical_mono ?_).trans_eq (Ideal.IsPrime.radical inferInstance))
    refine sup_le (Ideal.map_le_iff_le_comap.mp hIP) ?_
    unfold Space.lamId
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes, ← AlgHom.commutes p]
      exact Ideal.mem_map_of_mem _
        (hlam (by unfold Space.lamId; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)))
    · rw [Ideal.span_le]
      rintro _ ⟨v, i, g, hg, hΨ, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_one, hψ, ← map_one p, ← map_sub]
      exact Ideal.mem_map_of_mem _ (hlam (by
        unfold Space.lamId
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨v, cor i, g, hg, hΨ, rfl⟩)))
  have hlift : ∀ (b : S₂.B) (y : S₃.B), β b = p y → ∃ c, y - algebraMap O S₃.B c ∈ P := by
    intro b y hy
    obtain ⟨a, ha⟩ := @IsCO.res_surj O S₂.B _ _ _ _ hco₂ b
    rw [hm₂] at ha
    refine ⟨a, hpull _ ?_⟩
    rw [map_sub, AlgHom.commutes, ← hy, ← AlgHom.commutes β, ← map_sub]
    exact hQ ha
  have hmid : ∀ g : F.G0, S₃.aB g 1 - 1 ∈ P :=
    frobenius_corner_middle_mem hF S₃ P hPp hlam
      (fun g h => hqeq _ _ (by rw [map_mul, map_mul]; exact UpperTheory.V.Fr.mid_mul _ hc.odd g h))
      (fun v g => hqeq _ _ (hc.mid v g))
  refine frobenius_corner_maximalIdeal_le hF (Or.inr rfl) S₃ P (le_sup_left.trans hlam) ?_ ?_
  · intro x hx
    obtain ⟨L, hL, hxL⟩ := hx
    have hqx : q (S₃.inc x) ∈ (S₃.u.map (q : S₃.A →+* K)).mon 0 := by
      refine ⟨L, hL, ?_⟩
      have e : S₃.inc x = (L.map (fun s => S₃.u.r s.1 s.2.1 s.2.2)).prod := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_list_prod, List.map_map]
        exact hxL
      rw [e, map_list_prod, List.map_map]
      rfl
    obtain h0 | ⟨T, y, hy, hxy⟩ := frobenius_corner_monomial _ _ hc 0 _ hqx
    · refine ⟨0, ?_⟩
      simpa using hqeq x 0 (by rw [h0, map_zero, map_zero])
    · obtain ⟨L₂, hL₂, rfl⟩ := hy
      have hy₂mon : ((L₂.map (fun s => S₂.u.r s.1 s.2.1 s.2.2)).prod : S₂.R) ∈ S₂.ρ.mon 0 := by
        refine ⟨L₂, hL₂, ?_⟩
        rw [SubmonoidClass.coe_list_prod, List.map_map]
        rfl
      obtain ⟨b₂, hb₂⟩ : ∃ b₂ : S₂.B, S₂.inc b₂ = (L₂.map (fun s => S₂.u.r s.1 s.2.1 s.2.2)).prod :=
        ⟨⟨_, S₂.mon_mem hy₂mon⟩, Subtype.ext rfl⟩
      have hyval : (L₂.map fun s => (S₂.u.map (ξ : S₂.A →+* K)).r s.1 s.2.1 s.2.2).prod = j (β b₂) := by
        rw [← hβ, hb₂, map_list_prod, List.map_map]
        rfl
      obtain ⟨y₃, hy₃⟩ := hp (β b₂)
      obtain ⟨c, hc'⟩ := hlift b₂ y₃ hy₃.symm
      have ht : (T.map fun g => (S₃.u.map (q : S₃.A →+* K)).r g 1 1).prod
          = j (p (T.map fun g => S₃.aB g 1).prod) := by
        rw [← hpq, map_list_prod, map_list_prod, List.map_map, List.map_map]
        rfl
      have hmk : ∀ g, Ideal.Quotient.mk P (S₃.aB g 1) = 1 := fun g => by
        rw [← map_one (Ideal.Quotient.mk P)]
        exact Ideal.Quotient.eq.mpr (hmid g)
      have ht1 : (T.map fun g => S₃.aB g 1).prod - 1 ∈ P := by
        rw [← Ideal.Quotient.eq, map_one, map_list_prod, List.map_map]
        simp [Function.comp_def, hmk]
      have hx2 : x - (T.map fun g => S₃.aB g 1).prod * y₃ ∈ P := by
        refine hqeq _ _ ?_
        rw [hxy, hyval, ht, hpq, map_mul p, map_mul j, hy₃]
      refine ⟨c, ?_⟩
      have e : x - algebraMap O S₃.B c = (x - (T.map fun g => S₃.aB g 1).prod * y₃)
          + ((T.map fun g => S₃.aB g 1).prod - 1) * y₃ + (y₃ - algebraMap O S₃.B c) := by ring
      rw [e]
      exact P.add_mem (P.add_mem hx2 (P.mul_mem_right _ ht1)) hc'
  · intro v i g
    fin_cases i
    · exact hlift _ _ (hψ v 0 g)
    · refine ⟨1, ?_⟩
      show S₃.ψB v 1 g - algebraMap O S₃.B 1 ∈ P
      rw [map_one]
      have e : S₃.ψB v 1 g - 1
          = (S₃.aB (F.loc0 v g) 1 - 1) - (S₃.aB (F.loc0 v g) 1 - S₃.ψB v 1 g) := by ring
      rw [e]
      exact P.sub_mem (hmid _) (hqeq _ _ (hc.mid v g))
    · exact hlift _ _ (hψ v 1 g)
private theorem finite_lambda_two_three_surjection_compat {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} (hF : F.Ok C₀) (S₂ : Space O F 2) (S₃ : Space O F 3)
    (I₂ : Ideal S₂.B) (hI₂ : S₂.FinLam I₂) (hT : ∀ ξ : Ideal S₂.A, ξ.IsPrime → S₂.u.TI ξ → I₂ ≤ S₂.π ξ)
    (C : Type) [CommRing C] [Algebra O C] [Nontrivial C] (K : Type) [CommRing K] [Algebra O K]
    (p : S₃.B →ₐ[O] C) (q : S₃.A →ₐ[O] K) (j : C →ₐ[O] K) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hj : Function.Injective j) (hpq : ∀ b, q (S₃.inc b) = j (p b)) (hker : RingHom.ker q = S₃.u.ee) :
    ∃ I₃ : Ideal S₃.B, S₃.FinLam I₃ ∧ ∀ ξ : Ideal S₃.A, ξ.IsPrime → S₃.u.TE ξ → I₃ ≤ S₃.π ξ := by
  obtain ⟨hcoB, -⟩ := co_B hF (Or.inr rfl) S₃
  haveI := hcoB
  haveI hcoC : IsCO O C := co_quot O S₃.B C p hp
  letI : Algebra C K := j.toRingHom.toAlgebra
  haveI : IsScalarTower O C K := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have hjinj : Function.Injective (algebraMap C K) := hj
  have hcone : Cone O C (S₃.u.map (q : S₃.A →+* K)) :=
    frobenius_corner_cone_map S₃.B S₃.A C K p (q : S₃.A →+* K) (fun c => hpq c) S₃.u (cone_u hF (Or.inr rfl) S₃).1
  have hodd : ∀ (g : F.G0) (i k : Fin 3), Odd (w 3 i - w 3 k) →
      (S₃.u.map (q : S₃.A →+* K)).r g i k = 0 := by
    intro g i k h
    show q (S₃.u.r g i k) = 0
    rw [← RingHom.mem_ker, hker]
    exact Ideal.subset_span ⟨g, i, k, h, rfl⟩
  obtain ⟨σ, hc⟩ := exists_frobenius_corner _ hodd (frobenius_corner_units hF C K _ hcone)
  obtain ⟨ξ, β, hξσ, hβ⟩ := alg hF (Or.inl rfl) S₂ C K hjinj σ (frobenius_corner_mem_cone C K _ σ hc hcone)
  refine ⟨(I₂.map β).comap p, finite_lambda_surjective_injective_lift hF S₂ S₃ I₂ hI₂ C K p q j hp hj hpq σ ξ β hc hξσ hβ, ?_⟩
  intro P hP hTE
  unfold NRep.TE NRep.OffTri at hTE
  obtain ⟨⟨hTP, hTM⟩, -, hee⟩ := hTE
  have hkerP : RingHom.ker q ≤ P := hker ▸ hee
  haveI hP' : (P.map q).IsPrime := Ideal.map_isPrime_of_surjective hq hkerP
  have hPc : (P.map q).comap q = P := by
    rw [Ideal.comap_map_of_surjective _ hq]
    exact sup_eq_left.mpr hkerP
  have hξr : ∀ g (a b : Fin 2), ξ (S₂.u.r g a b) = q (S₃.u.r g (cor a) (cor b)) := by
    intro g a b
    have e : (S₂.u.map (ξ : S₂.A →+* K)).r g a b = σ.r g a b := by rw [hξσ]
    rw [hc.r g a b] at e
    exact e
  have hTI : S₂.u.TI ((P.map q).comap ξ) := by
    unfold NRep.TI NRep.OffTri
    refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide)⟩
    · intro h
      apply hTP
      rw [NRep.triP, Ideal.span_le]
      rintro _ ⟨g, i, k, hki, rfl⟩
      fin_cases i <;> fin_cases k <;> first
        | exact absurd hki (by decide)
        | exact hee (Ideal.subset_span ⟨g, _, _, by decide, rfl⟩)
        | (rw [← hPc]
           have h1 := h (Ideal.subset_span ⟨g, 1, 0, by decide, rfl⟩)
           rw [Ideal.mem_comap, hξr] at h1
           exact h1)
    · intro h
      apply hTM
      rw [NRep.triM, Ideal.span_le]
      rintro _ ⟨g, i, k, hki, rfl⟩
      fin_cases i <;> fin_cases k <;> first
        | exact absurd hki (by decide)
        | exact hee (Ideal.subset_span ⟨g, _, _, by decide, rfl⟩)
        | (rw [← hPc]
           have h1 := h (Ideal.subset_span ⟨g, 0, 1, by decide, rfl⟩)
           rw [Ideal.mem_comap, hξr] at h1
           exact h1)
  have hT' := hT _ inferInstance hTI
  have hle : I₂.map β ≤ (P.map q).comap j := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    have hb' := hT' hb
    simp only [Space.π, Ideal.mem_comap] at hb' ⊢
    have e : j (β b) = ξ (S₂.inc b) := (hβ b).symm
    rw [e]
    exact hb'
  intro x hx
  rw [Ideal.mem_comap] at hx
  show S₃.inc x ∈ P
  rw [← hPc, Ideal.mem_comap, hpq]
  exact hle hx
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ (S₂ : Space O F 2) (S₃ : Space O F 3) (I₂ : Ideal S₂.B), S₂.FinLam I₂ → (∀ ξ : Ideal S₂.A, ξ.IsPrime → S₂.u.TI ξ → I₂ ≤ S₂.π ξ) → ∃ I₃ : Ideal S₃.B, S₃.FinLam I₃ ∧ ∀ ξ : Ideal S₃.A, ξ.IsPrime → S₃.u.TE ξ → I₃ ≤ S₃.π ξ := by
  intro l _ O _ _ _ _ F C₀ hF S₂ S₃ I₂ hI₂ hT
  by_cases htop : S₃.u.ee = ⊤
  · refine ⟨⊤, ?_, ?_⟩
    · show S₃.mB ≤ _
      rw [top_sup_eq, Ideal.radical_top]
      exact le_top
    · intro P hP hTE
      exact absurd (top_le_iff.mp (htop ▸ hTE.2.2)) hP.ne_top
  · haveI : Nontrivial (S₃.B ⧸ S₃.u.ee.comap S₃.inc) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.comap_ne_top _ htop)
    exact finite_lambda_two_three_surjection_compat hF S₂ S₃ I₂ hI₂ hT (S₃.B ⧸ S₃.u.ee.comap S₃.inc) (S₃.A ⧸ S₃.u.ee)
      (Ideal.Quotient.mkₐ O _) (Ideal.Quotient.mkₐ O _) (Ideal.quotientMapₐ S₃.u.ee S₃.inc le_rfl)
      (Ideal.Quotient.mkₐ_surjective O _) (Ideal.Quotient.mkₐ_surjective O _)
      Ideal.quotientMap_injective (fun b => rfl) (Ideal.Quotient.mkₐ_ker O _)
end UpperTheory.V.Fr
