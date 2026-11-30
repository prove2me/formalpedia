-- Prove2me | solution 1 for GlobalTheory.EtaEulerProduct.inert_or_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:43:49.784813+00:00
-- url     : https://prove2.me/submissions/c2c42943-bf8c-421c-ba94-71665dc8b8d7

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_09.Thm_GlobalTheory_InertField_isField_of_inert
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ad.hex_81.Thm_GlobalTheory_SplitPlace_not_isField_of_split
import Theorems.hex_61.hex_7c.Thm_GlobalTheory_UnramConjUnit_conj_ne_id
import Theorems.hex_44.hex_f3.Thm_GlobalTheory_quadratic_unramified_iff_inert_or_split
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
noncomputable section
namespace GlobalTheory.EtaEulerProduct
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [StarRing E] in
private theorem isGalois_card_two_of_isCMExt {σ : E →ₐ[F] E} (h : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ) :
    IsGalois F E ∧ Nat.card Gal(E/F) = 2 ∧ ∃ τ : Gal(E/F), τ ≠ 1 ∧ ∀ x, τ x = σ x := by
  have hfin : Module.finrank F E = 2 := h.2.2.1
  have hne := _root_.GlobalTheory.UnramConjUnit.conj_ne_id h
  have hbij : Function.Bijective σ :=
    ⟨σ.injective, σ.toLinearMap.injective_iff_surjective.mp σ.injective⟩
  let τ : Gal(E/F) := AlgEquiv.ofBijective σ hbij
  have hτ : ∀ x, τ x = σ x := fun x => rfl
  have hτ1 : τ ≠ 1 := by
    intro h1; apply hne; intro e
    have := congrArg (fun g : Gal(E/F) => g e) h1
    simpa [hτ] using this
  have hle : Nat.card Gal(E/F) ≤ 2 := by
    rw [Nat.card_eq_fintype_card, ← hfin]; exact AlgEquiv.card_le
  have hge : 2 ≤ Nat.card Gal(E/F) :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨τ, 1, hτ1⟩⟩
  have hc : Nat.card Gal(E/F) = 2 := le_antisymm hle hge
  exact ⟨IsGalois.of_card_aut_eq_finrank F E (by rw [hc, hfin]), hc, τ, hτ1, hτ⟩
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [StarRing E] in
private theorem exists_sub_algebraMap_mem_of_inertiaDeg_eq_one (p : Ideal (𝓞 F)) [p.IsMaximal]
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver p]
    (hf : P.inertiaDeg (𝓞 F) = 1) (θ : 𝓞 E) : ∃ a : 𝓞 F, θ - algebraMap (𝓞 F) (𝓞 E) a ∈ P := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal p P] at hf
  letI := Ideal.Quotient.field p
  have htop := Subalgebra.bot_eq_top_of_finrank_eq_one hf
  have hx : Ideal.Quotient.mk P θ ∈ (⊥ : Subalgebra (𝓞 F ⧸ p) (𝓞 E ⧸ P)) :=
    htop ▸ Algebra.mem_top
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq, ← ha]
  rfl
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [StarRing E] in
private theorem conjIdeal_eq_smul_of_star_eq (τ : Gal(E/F)) (hs : ∀ x : E, star x = τ x)
    (P : Ideal (𝓞 E)) : _root_.Formalism.HermitianLatticesTheory.conjIdeal (K := E) P = τ • P := by
  unfold _root_.Formalism.HermitianLatticesTheory.conjIdeal
  rw [Ideal.pointwise_smul_def, Ideal.map]
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨s, hs', hr⟩
    refine ⟨s, hs', ?_⟩
    apply RingOfIntegers.ext
    show _ = (algebraMap (𝓞 E) E) r
    rw [hr, hs]; rfl
  · rintro ⟨s, hs', rfl⟩
    refine ⟨s, hs', ?_⟩
    show ((τ • s : 𝓞 E) : E) = _
    rw [hs]; rfl
end GlobalTheory.EtaEulerProduct
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaEulerProduct
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [StarRing E]
namespace GlobalTheory.EtaEulerProduct
namespace _root_.GlobalTheory.EtaEulerProduct
theorem _root_.solution {σ : E →ₐ[F] E} (h : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ)
    (hs : ∀ x : E, star x = σ x) (hE : _root_.Formalism.HermitianLatticesTheory.IsCMUnram E) (v : HeightOneSpectrum (𝓞 F)) :
    (IsField (_root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E) ∧ (v.asIdeal.primesOver (𝓞 E)).ncard = 1 ∧
      ∀ P ∈ v.asIdeal.primesOver (𝓞 E), _root_.Formalism.HermitianLatticesTheory.conjIdeal (K := E) P = P ∧
        Ideal.absNorm P = Ideal.absNorm v.asIdeal ^ 2) ∨
    (¬ IsField (_root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E) ∧ (v.asIdeal.primesOver (𝓞 E)).ncard = 2 ∧
      ∀ P ∈ v.asIdeal.primesOver (𝓞 E), _root_.Formalism.HermitianLatticesTheory.conjIdeal (K := E) P ≠ P ∧
        Ideal.absNorm P = Ideal.absNorm v.asIdeal) := by
  obtain ⟨hG, hc, τ, hτ1, hτ⟩ := isGalois_card_two_of_isCMExt h
  have hfin : Module.finrank F E = 2 := h.2.2.1
  have hsτ : ∀ x : E, star x = τ x := fun x => (hs x).trans (hτ x).symm
  set p := v.asIdeal with hp
  haveI : p.IsMaximal := v.isMaximal
  have hcount := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 E) Gal(E/F)
  rw [hc] at hcount
  obtain ⟨P, hP⟩ : (p.primesOver (𝓞 E)).Nonempty := Set.Nonempty.of_subtype
  haveI : P.IsPrime := hP.1
  haveI : P.LiesOver p := hP.2
  haveI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  have he := Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(E/F)
  have hf := Ideal.inertiaDegIn_eq_inertiaDeg p P Gal(E/F)
  have hfix : (p.primesOver (𝓞 E)).ncard = 1 → ∀ g : Gal(E/F), g • P = P := by
    intro h1 g
    obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp h1
    have h1 : g • P ∈ p.primesOver (𝓞 E) := ⟨inferInstance, inferInstance⟩
    rw [hQ] at h1 hP
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp hP]
  have hdvd : p.ramificationIdxIn (𝓞 E) * p.inertiaDegIn (𝓞 E) ∣ 2 := Dvd.intro_left _ hcount
  have he1 : p.ramificationIdxIn (𝓞 E) = 1 := by
    by_contra hne
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hne (Nat.eq_one_of_mul_eq_one_right h1)
    · have hn : (p.primesOver (𝓞 E)).ncard = 1 := by rw [h2] at hcount; omega
      have hed : p.ramificationIdxIn (𝓞 E) ∣ 2 := Dvd.intro _ h2
      have he2 : p.ramificationIdxIn (𝓞 E) = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hed with h | h
        · exact absurd h hne
        · exact h
      have hf1 : P.inertiaDeg (𝓞 F) = 1 := by rw [← hf]; rw [he2] at h2; omega
      obtain ⟨θ, t, ht, hθ⟩ := hE.2.2 P inferInstance
      obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_of_inertiaDeg_eq_one p P hf1 θ
      have htτ : t = τ • θ := by
        apply RingOfIntegers.ext
        show (algebraMap (𝓞 E) E) t = _
        rw [ht, hsτ]; rfl
      have hfixa : τ • algebraMap (𝓞 F) (𝓞 E) a = algebraMap (𝓞 F) (𝓞 E) a := by
        apply RingOfIntegers.ext
        show τ ((algebraMap (𝓞 F) (𝓞 E) a : 𝓞 E) : E) = _
        exact τ.commutes' _ |>.trans rfl
      have hmem : τ • (θ - algebraMap (𝓞 F) (𝓞 E) a) ∈ τ • P :=
        Ideal.smul_mem_pointwise_smul _ _ _ ha
      rw [hfix hn τ, smul_sub, hfixa, ← htτ] at hmem
      apply hθ
      have := sub_mem ha hmem
      simpa using this
  have hunr : ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
    intro w hw
    rw [Algebra.isUnramifiedAt_iff_of_isDedekindDomain]
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p w.asIdeal Gal(E/F)]
    exact he1
  have hio := (_root_.GlobalTheory.quadratic_unramified_iff_inert_or_split F E hfin v).mp hunr
  rw [he1, one_mul] at hcount
  have hnorm : ∀ Q ∈ p.primesOver (𝓞 E),
      Ideal.absNorm Q = Ideal.absNorm p ^ p.inertiaDegIn (𝓞 E) := by
    intro Q hQ
    haveI : Q.IsPrime := hQ.1
    haveI : Q.LiesOver p := hQ.2
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(E/F), Ideal.absNorm_pow_inertiaDeg p Q]
  have hdvd2 : (p.primesOver (𝓞 E)).ncard ∣ 2 := Dvd.intro _ hcount
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with hn | hn
  · left
    have hf2 : p.inertiaDegIn (𝓞 E) = 2 := by rw [hn] at hcount; omega
    have hprime : (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal).IsPrime := by
      rcases hio with h' | h'
      · exact h'
      · rw [← hp, hn] at h'; omega
    refine ⟨_root_.GlobalTheory.InertField.isField_of_inert F E hfin v hprime, hn, fun Q hQ => ?_⟩
    haveI : Q.IsPrime := hQ.1
    haveI : Q.LiesOver p := hQ.2
    refine ⟨?_, by rw [hnorm Q hQ, hf2]⟩
    rw [conjIdeal_eq_smul_of_star_eq τ hsτ]
    obtain ⟨R, hR⟩ := Set.ncard_eq_one.mp hn
    have h1 : τ • Q ∈ p.primesOver (𝓞 E) := ⟨inferInstance, inferInstance⟩
    rw [hR] at h1 hQ
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp hQ]
  · right
    have hf1 : p.inertiaDegIn (𝓞 E) = 1 := by rw [hn] at hcount; omega
    refine ⟨_root_.GlobalTheory.SplitPlace.not_isField_of_split F E hfin v hn, hn, fun Q hQ => ?_⟩
    haveI : Q.IsPrime := hQ.1
    haveI : Q.LiesOver p := hQ.2
    refine ⟨?_, by rw [hnorm Q hQ, hf1, pow_one]⟩
    rw [conjIdeal_eq_smul_of_star_eq τ hsτ]
    intro hQτ
    obtain ⟨Q₁, Q₂, hne, hQ12⟩ := Set.ncard_eq_two.mp hn
    have hall : ∀ R ∈ p.primesOver (𝓞 E), R = Q := by
      intro R hR
      haveI : R.IsPrime := hR.1
      haveI : R.LiesOver p := hR.2
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p Q R Gal(E/F)
      obtain ⟨x, y, hxy, huniv⟩ := Nat.card_eq_two_iff.mp hc
      have hg' : g = 1 ∨ g = τ := by
        have hgm : g ∈ ({x, y} : Set Gal(E/F)) := huniv ▸ Set.mem_univ g
        have h1m : (1 : Gal(E/F)) ∈ ({x, y} : Set Gal(E/F)) := huniv ▸ Set.mem_univ 1
        have hτm : τ ∈ ({x, y} : Set Gal(E/F)) := huniv ▸ Set.mem_univ τ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgm h1m hτm
        rcases hgm with rfl | rfl <;> rcases h1m with h1 | h1 <;> rcases hτm with h2 | h2 <;>
          first
          | exact Or.inl h1.symm
          | exact Or.inr h2.symm
          | exact absurd (h1.trans h2.symm) (Ne.symm hτ1)
      rcases hg' with rfl | rfl
      · rw [← hg, one_smul]
      · rw [← hg, hQτ]
    have h1 := hall Q₁ (hQ12 ▸ Set.mem_insert _ _)
    have h2 := hall Q₂ (hQ12 ▸ Set.mem_insert_of_mem _ rfl)
    exact hne (h1.trans h2.symm)
end _root_.GlobalTheory.EtaEulerProduct
end GlobalTheory.EtaEulerProduct
