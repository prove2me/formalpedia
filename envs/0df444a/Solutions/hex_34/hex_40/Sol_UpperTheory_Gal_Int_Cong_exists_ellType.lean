-- Prove2me | solution 1 for UpperTheory.Gal.Int.Cong.exists_ellType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:05.787947+00:00
-- url     : https://prove2.me/submissions/2090441e-894d-4297-b749-cc336b2f45ad

import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_09.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFreeSurjZmod
import Definitions.hex_4c.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_ExistsEllType
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_69.hex_a6.Thm_GlobalTheory_CongW_TypeExists_exists_congruence_surj
import Theorems.hex_a4.hex_17.Thm_GlobalTheory_CongW_TypeExists_exists_type_surj
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} {l : ℕ} [Fact l.Prime]
namespace UpperTheory.Gal.Int.Cong
theorem _root_.solution (ha : 1 ≤ a) (w₀ : HeightOneSpectrum (𝓞 E)) (hl : ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal)
    (N : Set (GL (Fin a) (w₀.adicCompletion E))) (hN : N ∈ nhds (1 : GL (Fin a) (w₀.adicCompletion E))) (m₀ : ℕ) :
    ∃ (m : ℕ) (J : Subgroup (GL (Fin a) (w₀.adicCompletion E))) (θ : J →* Multiplicative (ZMod (l ^ m))), m₀ ≤ m ∧
      (J : Set (GL (Fin a) (w₀.adicCompletion E))) ⊆ N ∧ IsOpen (J : Set (GL (Fin a) (w₀.adicCompletion E))) ∧
      IsCompact (J : Set (GL (Fin a) (w₀.adicCompletion E))) ∧ (∀ x ∈ J, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1) ∧
      Function.Surjective θ ∧ ∀ χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ, χ ≠ 1 →
        ∀ (σ : SmIrr (GL (Fin a) (w₀.adicCompletion E))) (v : σ.V), v ≠ 0 →
          (∀ g : J, σ.ρ g v = ((χ (θ g) : ℂˣ) : ℂ) • v) → GlobalTheory.SmGL.IsCuspidal σ.ρ := by
  classical
  have hlp : l.Prime := Fact.out
  have hchar : ∀ {M : ℕ} [NeZero M] (χ : Multiplicative (ZMod M) →* ℂˣ) (z : Multiplicative (ZMod M)),
      χ z = χ (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd z).val := by
    intro M _ χ z
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · obtain rfl : a = 1 := by omega
    obtain ⟨N', hN'N, hN'o, h1N'⟩ := mem_nhds_iff.1 hN
    obtain ⟨J, θ, hJN, hJo, hJc, hJtf, hθ⟩ :=
      TypeExists.exists_congruence_surj (E := E) (l := l) (a := 1) le_rfl w₀ hl m₀ N' hN'o h1N'
    refine ⟨m₀, J, θ, le_rfl, hJN.trans hN'N, hJo, hJc, hJtf, hθ, fun χ _ σ _ _ _ => ⟨σ.smooth, fun s d e he => absurd ?_ he⟩⟩
    refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
    refine Units.ext (Matrix.ext fun i j => ?_)
    obtain rfl : i = j := Subsingleton.elim _ _
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective i
    have h := (GlobalTheory.SmGL.mem_unipRad.1 hu).2 b i i
    rw [Matrix.one_apply_eq] at h
    rw [h, Units.val_one, Matrix.one_apply_eq]
  · obtain ⟨m, hmm, J, lam, hJo, hJc, hJN, hJtf, hsurj, hsc⟩ :=
      TypeExists.exists_type_surj E w₀ a l hlp hl ha2 N hN m₀
    refine ⟨m, J, lam, hmm, hJN, hJo, hJc,
      fun x hx k hk hxk => hJtf x hx (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, hxk⟩), hsurj, fun χ hχ σ v hv0 hv => ?_⟩
    haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ hlp.ne_zero⟩
    refine hsc (χ (Multiplicative.ofAdd 1)) ?_ (fun h => hχ (MonoidHom.ext fun z => ?_)) σ v hv0 fun g => ?_
    · rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
    · rw [hchar χ z, h, one_pow, MonoidHom.one_apply]
    · rw [hv g, hchar χ (lam g)]
end UpperTheory.Gal.Int.Cong
