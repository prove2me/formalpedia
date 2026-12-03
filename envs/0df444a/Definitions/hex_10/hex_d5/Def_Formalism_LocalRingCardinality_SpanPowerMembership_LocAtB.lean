-- Prove2me | Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:59:54.885901+00:00
-- url     : https://prove2.me/theorems/10d532eb-52d4-5db0-b02f-414d66a7020a
-- title:
--   Loc At B
-- statement:
--   Definitions and structural lemmas for Loc At B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_5e.Thm_P2M_Formalism_BasicNotions_Examples__LocF_emb_cont_73c680fc7d35
import Theorems.hex_5d.hex_ba.Thm_P2M_Formalism_BasicNotions_Examples__LocF_emb_finite_635c9e87fdb2
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_41.hex_45.Thm_P2M_Formalism_BasicNotions_Examples__LocF_padicCharacter_spec_bf1743de53a9
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c


set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
def intSub (K A : Type) [Field K] [ValuativeRel K] [CommRing A] [Algebra K A] : Subring A :=
  (integralClosure 𝒪[K] A).toSubring
def psiTr (l : ℕ) [Fact l.Prime] (K A : Type) [Field K] [CommRing A] [Algebra K A] [Algebra ℚ_[l] K] :
    AddChar A ℂ :=
  letI := ((algebraMap K A).comp (algebraMap ℚ_[l] K)).toAlgebra
  (LocF.psi0 l).compAddMonoidHom (Algebra.trace ℚ_[l] A).toAddMonoidHom
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (sig : E →ₐ[F] E) (hsig : ∀ x, sig (sig x) = x) (h2 : Module.finrank F E = 2)
  (v : HeightOneSpectrum (𝓞 F))
theorem resChar_prime : (resChar v).Prime := by
  show (ringChar (𝓞 F ⧸ v.asIdeal)).Prime
  haveI : v.asIdeal.IsPrime := v.isPrime
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := by
    first
    | exact Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    | exact Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    | infer_instance
  exact (CharP.char_is_prime_or_zero (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal))).resolve_right
    (CharP.char_ne_zero_of_finite (𝓞 F ⧸ v.asIdeal) _)
theorem resChar_mem : ((resChar v : ℕ) : 𝓞 F) ∈ v.asIdeal := by
  show ((ringChar (𝓞 F ⧸ v.asIdeal) : ℕ) : 𝓞 F) ∈ v.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  first
  | exact ringChar.Nat.cast_ringChar
  | exact CharP.cast_eq_zero _ _
def cjT : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E) :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.map (AlgHom.id _ _) sig)
    (Algebra.TensorProduct.map (AlgHom.id _ _) sig)
    (by ext x; simp [hsig]) (by ext x; simp [hsig])
def locAtC : LocAt F E sig v :=
  haveI : Fact (resChar v).Prime := ⟨resChar_prime v⟩
  letI := LocF.vrel v
  letI := (LocF.emb v (resChar v) (resChar_mem v)).toAlgebra
  letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) := moduleTopology (v.adicCompletion F) _
  letI : MeasurableSpace (v.adicCompletion F ⊗[F] E) := borel _
  { Fp := v.adicCompletion F
    Ep := v.adicCompletion F ⊗[F] E
    lf := LocF.isLocalField v
    char0 := inferInstance
    ιF := algebraMap F _
    ιE := (Algebra.TensorProduct.includeRight : E →ₐ[F] v.adicCompletion F ⊗[F] E).toRingHom
    compat := fun a => by
      show (1 : v.adicCompletion F) ⊗ₜ[F] algebraMap F E a = (algebraMap F (v.adicCompletion F) a) ⊗ₜ[F] (1 : E)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one a, TensorProduct.smul_tmul]
    dense := v.denseRange_algebraMap F
    val := fun x y => by
      show Valued.v (algebraMap F (v.adicCompletion F) x) ≤ Valued.v (algebraMap F (v.adicCompletion F) y) ↔ _
      rw [adicCompl_val_algebraMap, adicCompl_val_algebraMap]
    free := inferInstance
    rank := by rw [Module.finrank_baseChange, h2]
    span := by
      rw [eq_top_iff]
      rintro x -
      induction x using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem ha hb
      | tmul a x =>
        have : a ⊗ₜ[F] x = a • ((1 : v.adicCompletion F) ⊗ₜ[F] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    top := ⟨rfl⟩
    borel := ⟨rfl⟩
    cj := cjT sig hsig v
    cj_ιE := fun _ => rfl
    O := intSub _ _
    O_def := fun _ => Iff.rfl
    ellPrime := ⟨resChar_prime v⟩
    qlCont := LocF.emb_cont v _ _
    qlFin := LocF.emb_finite v _ _
    psiE := psiTr (resChar v) (v.adicCompletion F) _
    psiE_def := fun _ => LocF.padicCharacter_spec _ _
    split := none }
end Gen
section HostLoc
variable {R : Ranks} (H : Host R)
theorem conjF_conjF (x : H.E) : conjF H (conjF H x) = x := by
  show H.conj (H.conj x) = x
  have hcc : R.toFrame.cc * R.toFrame.cc = 1 := by
    refine Prod.ext ?_ ?_
    · first
      | decide
      | rfl
      | simp [Formalism.HC.Frame.cc]
    · first
      | exact mul_one _
      | simp [Formalism.HC.Frame.cc]
  have hc2 : H.conj * H.conj = 1 := by
    show H.gal.symm R.toFrame.cc * H.gal.symm R.toFrame.cc = 1
    rw [← map_mul, hcc, map_one]
  calc H.conj (H.conj x) = (H.conj * H.conj) x := rfl
    _ = x := by rw [hc2]; rfl
theorem finrank_FE : Module.finrank H.F H.E = 2 := by
  classical
  have hcc : ∀ y, conjF H (conjF H y) = y := conjF_conjF H
  have hdpos : 0 < H.d := lt_of_le_of_lt (Nat.zero_le _) H.qd_big.2
  have hb0 : H.sqd ≠ 0 := by
    intro h0
    have h1 := H.sqd_sq
    rw [h0] at h1
    have h3 : (H.d : H.E) = 0 := by linear_combination h1
    exact hdpos.ne' (by exact_mod_cast h3)
  have hb : conjF H H.sqd = -H.sqd := by
    show H.conj H.sqd = -H.sqd
    have h1 := H.gal_sqd H.conj
    have hg1 : H.gal H.conj = R.toFrame.cc := H.gal.apply_symm_apply _
    rw [hg1] at h1
    have hc : (((R.toFrame.cc.1.2 : ℤˣ) : ℤ)) = -1 := by
      first
      | rfl
      | decide
      | simp [Formalism.HC.Frame.cc]
    rw [h1, hc]
    simp
  have hfix : ∀ x, conjF H x = x → ∃ a, algebraMap H.F H.E a = x :=
    fun x hx => ⟨⟨x, (conj_eq_self_iff H x).1 hx⟩, rfl⟩
  have hbF : H.sqd ∉ Set.range (algebraMap H.F H.E) := by
    rintro ⟨a, ha⟩
    apply hb0
    have h1 : conjF H H.sqd = H.sqd := by rw [← ha]; exact (conjF H).commutes a
    have h2 : (2 : H.E) * H.sqd = 0 := by linear_combination hb - h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmonic : (Polynomial.X ^ 2 + Polynomial.C (H.d : H.F) : Polynomial H.F).Monic := by
    first
    | exact Polynomial.monic_X_pow_add_C _ two_ne_zero
    | exact Polynomial.monic_X_pow_add_C _ (by norm_num)
    | monicity!
  have haeval : Polynomial.aeval H.sqd (Polynomial.X ^ 2 + Polynomial.C (H.d : H.F) : Polynomial H.F) = 0 := by
    simp [H.sqd_sq]
  have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.C (H.d : H.F) : Polynomial H.F) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Polynomial.natDegree_X_pow_add_C]
      decide
    · intro a ha
      apply hbF
      have ha' : a ^ 2 + (H.d : H.F) = 0 := by simpa using ha
      have hx : (algebraMap H.F H.E a) ^ 2 + (H.d : H.E) = 0 := by
        rw [← map_pow, ← map_natCast (algebraMap H.F H.E) H.d, ← map_add, ha', map_zero]
      have hsq : (H.sqd - algebraMap H.F H.E a) * (H.sqd + algebraMap H.F H.E a) = 0 := by
        linear_combination H.sqd_sq - hx
      rcases mul_eq_zero.mp hsq with h | h
      · exact ⟨a, (sub_eq_zero.mp h).symm⟩
      · exact ⟨-a, by rw [map_neg]; linear_combination -h⟩
  have hmin : (Polynomial.X ^ 2 + Polynomial.C (H.d : H.F) : Polynomial H.F) = minpoly H.F H.sqd :=
    minpoly.eq_of_irreducible_of_monic hirr haeval hmonic
  have hint : IsIntegral H.F H.sqd := ⟨_, hmonic, haeval⟩
  have htop : IntermediateField.adjoin H.F {H.sqd} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hA : conjF H ((x + conjF H x) / 2) = (x + conjF H x) / 2 := by
      rw [map_div₀, map_add, hcc, map_ofNat]
      ring
    have hB : conjF H ((x - conjF H x) / (2 * H.sqd)) = (x - conjF H x) / (2 * H.sqd) := by
      rw [map_div₀, map_sub, map_mul, hcc, map_ofNat, hb]
      first
      | (field_simp; ring)
      | field_simp
      | ring
    obtain ⟨a1, ha1⟩ := hfix _ hA
    obtain ⟨a2, ha2⟩ := hfix _ hB
    have hx : x = algebraMap H.F H.E a1 + algebraMap H.F H.E a2 * H.sqd := by
      rw [ha1, ha2]
      first
      | (field_simp; ring)
      | field_simp
      | ring
    rw [hx]
    exact add_mem (IntermediateField.algebraMap_mem _ a1)
      (mul_mem (IntermediateField.algebraMap_mem _ a2) (IntermediateField.mem_adjoin_simple_self H.F H.sqd))
  have hfin : Module.finrank H.F (IntermediateField.adjoin H.F {H.sqd}) = (minpoly H.F H.sqd).natDegree :=
    IntermediateField.adjoin.finrank hint
  rw [← hmin, Polynomial.natDegree_X_pow_add_C] at hfin
  rw [← hfin]
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finrank_eq.symm
def slocH (v : HeightOneSpectrum (𝓞 H.F)) : LocAt H.F H.E (conjF H) v :=
  locAtC (conjF H) (conjF_conjF H) (finrank_FE H) v
end HostLoc
end Formalism.BasicNotions.Examples₂


