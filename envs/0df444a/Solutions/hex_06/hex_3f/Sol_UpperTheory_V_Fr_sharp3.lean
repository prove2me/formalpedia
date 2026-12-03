-- Prove2me | solution 1 for UpperTheory.V.Fr.sharp3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:33:25.146832+00:00
-- url     : https://prove2.me/submissions/01fe0dff-d192-4bb9-bc7e-b7e0857b3e3a

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_b5.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HasObs
import Definitions.hex_e7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SumLe
import Definitions.hex_ec.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EnnrealVolumeRatioStepCancel
import Definitions.hex_12.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Detsec
import Definitions.hex_fa.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ThickOfDer
import Definitions.hex_c9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AnnOfFlat
import Definitions.hex_7a.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Oddm
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_KrullDimLtOfNotLeTriangular
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_a5.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ChainedOfComap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_1b.hex_32.Thm_GlobalTheory_FormalIsogeny_ringKrullDim_mvPowerSeries
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
import Theorems.hex_d4.hex_b3.Thm_UpperTheory_V_Fr_Frame_Low_map
import Theorems.hex_47.hex_d4.Thm_UpperTheory_V_Fr_Space_At_comp
import Theorems.hex_93.hex_cd.Thm_UpperTheory_V_Fr_c1ch
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_bf.hex_62.Thm_UpperTheory_V_Fr_detsec
import Theorems.hex_c4.hex_ed.Thm_UpperTheory_V_Fr_epres
import Theorems.hex_0c.hex_67.Thm_UpperTheory_V_Fr_gpos
import Theorems.hex_bb.hex_19.Thm_UpperTheory_V_Fr_krull_dim_lt_of_not_le_triangular
import Theorems.hex_58.hex_de.Thm_UpperTheory_V_Fr_loc_rho
import Theorems.hex_61.hex_8a.Thm_UpperTheory_V_Fr_oddm
import Theorems.hex_12.hex_4b.Thm_UpperTheory_V_Fr_pres
import Theorems.hex_00.hex_d4.Thm_UpperTheory_V_Fr_thick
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
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
private theorem dim_comap {A R : Type} [CommRing A] [CommRing R] (p : A →+* R) (hp : Function.Surjective p)
    (P : Ideal R) : ringKrullDim (A ⧸ P.comap p) = ringKrullDim (R ⧸ P) := by
  have h : RingHom.ker ((Ideal.Quotient.mk P).comp p) = P.comap p := by
    ext a; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [← h]
  exact ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hp))
private theorem chained_of_comap {A R : Type} [CommRing A] [CommRing R] (p : A →+* R) (hp : Function.Surjective p)
    (I : Ideal R) (D : ℕ) (h : Chained (I.comap p) D) : Chained I D := by
  have hm : (I.comap p).minimalPrimes = Ideal.comap p '' I.minimalPrimes :=
    Ideal.comap_minimalPrimes_eq_of_surjective hp I
  refine ⟨fun P hP => ?_, fun P hP Q hQ => ?_⟩
  · rw [← dim_comap p hp]
    exact h.1 _ (hm ▸ ⟨P, hP, rfl⟩)
  · have h1 := h.2 (P.comap p) (hm ▸ ⟨P, hP, rfl⟩) (Q.comap p) (hm ▸ ⟨Q, hQ, rfl⟩)
    have h2 : ∀ b, Relation.ReflTransGen (fun P Q : Ideal A => P ∈ (I.comap p).minimalPrimes ∧
        Q ∈ (I.comap p).minimalPrimes ∧ (D : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ (P ⊔ Q))) (P.comap p) b →
        Relation.ReflTransGen (fun P Q : Ideal R => P ∈ I.minimalPrimes ∧ Q ∈ I.minimalPrimes ∧
          (D : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ (P ⊔ Q))) P (b.map p) := by
      intro b hb
      induction hb with
      | refl => rw [Ideal.map_comap_of_surjective p hp]
      | tail _ hab ih =>
        refine ih.tail ?_
        obtain ⟨ha, hb, hd⟩ := hab
        rw [hm] at ha hb
        obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨b, hb, rfl⟩ := hb
        rw [Ideal.map_comap_of_surjective p hp, Ideal.map_comap_of_surjective p hp]
        refine ⟨ha, hb, ?_⟩
        have : (a ⊔ b).comap p = a.comap p ⊔ b.comap p := by
          conv_lhs => rw [← Ideal.map_comap_of_surjective p hp a, ← Ideal.map_comap_of_surjective p hp b,
            ← Ideal.map_sup, Ideal.comap_map_of_surjective p hp]
          exact sup_eq_left.2 (le_sup_of_le_left (Ideal.comap_mono bot_le))
        rwa [← dim_comap p hp, this]
    have h3 := h2 _ h1
    rwa [Ideal.map_comap_of_surjective p hp] at h3
private theorem cc_mem {σ O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Nontrivial R]
    (p : MvPowerSeries σ O →+* R) (f : MvPowerSeries σ O) (hf : p f = 0) :
    MvPowerSeries.constantCoeff f ∈ maximalIdeal O := by
  intro hu
  have := (MvPowerSeries.isUnit_iff_constantCoeff.2 hu).map p
  rw [hf] at this
  exact not_isUnit_zero this
private theorem detsec' (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (a b g D : ℕ) (hg : g ≠ 0) (f : Fin b → MvPowerSeries (Fin a ⊕ Fin g) O)
    (M : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin a ⊕ Fin g) O)) (h : a = b + D)
    (hf : ∀ i, MvPowerSeries.constantCoeff (f i) ∈ maximalIdeal O)
    (hM : ∀ i j, MvPowerSeries.constantCoeff (M i j) ∈ maximalIdeal O) :
    Chained (Ideal.span (Set.range f ∪ Set.range (M *ᵥ fun j => MvPowerSeries.X (.inr j)) ∪ {M.det})) D := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
  exact detsec O a b g D f M h hf hM
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ S : Space O F 3, ∀ (x : Ideal S.A) (L : S.Loc x), F.Big C₀ → ¬ S.u.triP ≤ x → ∃ I : Ideal L.R, L.Sharp I := by
  intro l _ O _ _ _ _ F C₀ hF S x L hB hx
  obtain ⟨-, -, hcmp, htri⟩ := loc_rho hF (Or.inr rfl) S x L
  have hoff : ∀ I : Ideal L.R, Chained I (3 * F.d + 1) → ∀ P ∈ I.minimalPrimes, L.ρ.OffTri P := by
    intro I hI P hP
    refine ⟨fun h => hP.1.1.ne_top (top_le_iff.1 ((htri hx).1 ▸ h)), fun h => ?_⟩
    have h1 := (krull_dim_lt_of_not_le_triangular hF (Or.inr rfl) S x L hB hx).1
    have h2 : ringKrullDim (L.R ⧸ P) ≤ ringKrullDim (L.R ⧸ L.ρ.triM) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)
    have h3 := ((hI.1 P hP).trans h2).trans_lt h1
    have h4 : 3 * F.d + 1 + 1 < 3 * F.d := by exact_mod_cast h3
    omega
  by_cases hee : S.u.ee ≤ x
  · obtain ⟨E⟩ := epres hF S x L hee
    have hG : ∀ i, E.Go i ∈ RingHom.ker E.p := fun i =>
      E.ker ▸ Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hFe : ∀ i, E.Fe i ∈ RingHom.ker E.p := fun i =>
      E.ker ▸ Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    choose M hM hGM using fun i => oddm L.O' E.a E.g (E.Go i) (E.odd i) (E.min _ (hG i))
    have hGo : E.Go = Matrix.of M *ᵥ fun j => MvPowerSeries.X (.inr j) := funext hGM
    have hch : Chained (Ideal.span {E.p (Matrix.of M).det}) (3 * F.d + 1) := by
      refine chained_of_comap E.p.toRingHom E.surj _ _ ?_
      have h1 := detsec' L.O' E.a E.b E.g _ (gpos hF S x L hx E) E.Fe (Matrix.of M) E.num
        (fun i => cc_mem E.p.toRingHom _ (hFe i)) hM
      rw [← hGo, Ideal.span_union, ← E.ker] at h1
      convert h1 using 1
      have : Ideal.span {E.p (Matrix.of M).det} = (Ideal.span {(Matrix.of M).det}).map E.p.toRingHom := by
        rw [Ideal.map_span, Set.image_singleton]; rfl
      rw [this, Ideal.comap_map_of_surjective E.p.toRingHom E.surj, sup_comm]
      rfl
    refine ⟨_, fun h => absurd hee h, fun P hP hne => ?_, hch, fun P hP => ?_⟩
    · rw [E.ee, Ideal.span_le, Set.range_subset_iff, not_forall] at hne
      obtain ⟨j, hj⟩ := hne
      rw [Ideal.span_singleton_le_iff_mem]
      refine (hP.mem_or_mem ?_).resolve_right hj
      have h1 : ((Matrix.of M).adjugate *ᵥ E.Go) j = (Matrix.of M).det * MvPowerSeries.X (.inr j) := by
        rw [hGo, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
      have h2 : ((Matrix.of M).adjugate *ᵥ E.Go) j ∈ RingHom.ker E.p := by
        rw [Matrix.mulVec, dotProduct]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hG i)
      rw [h1, RingHom.mem_ker, map_mul] at h2
      rw [h2]
      exact P.zero_mem
    · by_cases he : L.ρ.ee ≤ P
      · exact Or.inr (thick hF S x L E _ hGo P hP.1.1 ⟨hoff _ hch P hP, rfl, he⟩
          (hP.1.2 (Ideal.mem_span_singleton_self _)))
      · exact Or.inl ⟨hoff _ hch P hP, fun _ => he⟩
  · obtain ⟨N, N', p, f, hN, hp, hk⟩ := pres hF (Or.inr rfl) S x L
    have hch : Chained (⊥ : Ideal L.R) (3 * F.d + 1) := by
      refine chained_of_comap p.toRingHom hp _ _ ?_
      haveI hco : IsCO L.O' (MvPowerSeries (Fin N) L.O') := co_mvps L.O' L.O' (Fin N)
      haveI : IsNoetherianRing (MvPowerSeries (Fin N) L.O') := hco.toIsNoetherian
      haveI : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin N) L.O')) (MvPowerSeries (Fin N) L.O') :=
        hco.complete
      have h1 := c1ch (MvPowerSeries (Fin N) L.O') N' (3 * F.d + 1) f
        (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot) ⟨L.O', L.cO, L.dO, L.vO, inferInstance, _, hco⟩
        (fun i hu => by
          have h0 : f i ∈ RingHom.ker p := hk ▸ Ideal.subset_span ⟨i, rfl⟩
          have := hu.map p
          rw [RingHom.mem_ker.1 h0] at this
          exact not_isUnit_zero this)
        (by
          rw [GlobalTheory.FormalIsogeny.ringKrullDim_mvPowerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one,
            Nat.card_eq_fintype_card, Fintype.card_fin, hN]
          norm_cast
          omega)
      rw [← hk] at h1
      exact h1
    refine ⟨⊥, fun _ => rfl, fun _ _ _ => bot_le, hch, fun P hP => Or.inl ⟨hoff _ hch P hP, fun _ h => hee ?_⟩⟩
    exact ((hcmp P).2.2.1 h).trans ((Ideal.comap_mono (le_maximalIdeal hP.1.1.ne_top)).trans L.lies.le)
end UpperTheory.V.Fr
