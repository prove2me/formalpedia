-- Prove2me | solution 1 for GlobalTheory.LatAdLoc.mem_loc_latAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:38.915954+00:00
-- url     : https://prove2.me/submissions/6459deb1-fd70-4d95-9b22-ca9b993ccd46

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_92.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEq
import Theorems.hex_a3.hex_c7.Thm_GlobalTheory_LatAdLoc_latAd_eq_globLat
import Theorems.hex_e1.hex_70.Thm_GlobalTheory_LatAdLoc_incl_smul
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_LatAdLoc_exists_den_vec
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5c.hex_34.Thm_Formalism_UG_P_adelstab_incl_C
import Theorems.hex_61.hex_c5.Thm_Formalism_UG_P_afsplit_eps_idem
import Theorems.hex_71.hex_cf.Thm_Formalism_UG_P_afsplit_eps_int
import Theorems.hex_c8.hex_e6.Thm_Formalism_UG_P_levelafC_mem
import Theorems.hex_d5.hex_86.Thm_GlobalTheory_LocDict_eps_eq
import Theorems.hex_67.hex_4e.Thm_GlobalTheory_LocDict_exists_approx
import Theorems.hex_fe.hex_b9.Thm_GlobalTheory_LocDict_exists_inv_gen
import Theorems.hex_2c.hex_86.Thm_GlobalTheory_LocDict_one_tmul_mem
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_UnRep_SmallMat_exists_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LatAdLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.LatAdLoc
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (Q : HeightOneSpectrum (𝓞 E))
    (v : HeightOneSpectrum (𝓞 F)) (hQ : Formalism.L2.Col.IsOver v Q) {N : ℕ}
    (Lb : Submodule (𝓞 E) (Fin N → E)) (hspan : Submodule.span E (Lb : Set (Fin N → E)) = ⊤)
    (x : GL (Fin N) (E ⊗[F] 𝔸)) (w : Fin N → E) :
    w ∈ Formalism.HermitianLatticesTheory.loc (K := E) Q.asIdeal (latAd x Lb) ↔
      afsplitEps E v • (((x⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ
        fun i => ι (w i)) ∈ latS (F := F) 𝔸 𝒮 Lb := by
  rw [latAd_eq_globLat]
  have hpv : Q.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := hQ.symm
  have hp : Q.asIdeal.IsPrime := Q.isPrime
  have hs : ∀ e, (hc.sig : E →+* E) ((hc.sig : E →+* E) e) = e := fun e => star_star e
  have hfix : ∀ e : E, hc.sig e = e → ∃ a : F, algebraMap F E a = e := fun e he => (hc.fixed e).1 he
  constructor
  · rintro ⟨s, hsc, hsx⟩
    have key : ∀ s ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) Q.asIdeal,
        ∃ u ∈ 𝒮, u * ι (algebraMap (𝓞 E) E s) = afsplitEps E v := by
      intro s hs'
      induction hs' using Submonoid.closure_induction with
      | mem s h => exact GlobalTheory.LocDict.exists_inv_gen hc.sig hs hfix v Q.asIdeal hp hpv s h.1 h.2
      | one => exact ⟨_, afsplit_eps_int v, by rw [map_one, map_one, mul_one]⟩
      | mul a b _ _ ha hb =>
        obtain ⟨u, hu, e⟩ := ha
        obtain ⟨u', hu', e'⟩ := hb
        refine ⟨u * u', mul_mem hu hu', ?_⟩
        rw [map_mul, map_mul, mul_mul_mul_comm, e, e', afsplit_eps_idem]
    obtain ⟨u, hu, e⟩ := key s hsc
    have hsx' : ((x⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ
        (fun i => ι ((s • w) i)) ∈ latS (F := F) 𝔸 𝒮 Lb := hsx
    have h := Submodule.smul_mem (latS (F := F) 𝔸 𝒮 Lb) ⟨u, hu⟩ hsx'
    convert h using 1
    rw [incl_smul, Matrix.mulVec_smul, Subring.smul_def, smul_smul, e]
  · intro hx
    obtain ⟨d, hd0, hd⟩ := exists_den_vec Lb hspan
      (((x⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ fun i => ι (w i))
    obtain ⟨t, ht, y, hy, e⟩ := GlobalTheory.LocDict.exists_approx v d hd0
    have hinj : Function.Injective (algebraMap (𝓞 E) E) := IsFractionRing.injective (𝓞 E) E
    have htp : algebraMap (𝓞 F) (𝓞 E) t ∉ Q.asIdeal := by
      rw [← Ideal.mem_comap, hpv]; exact ht
    refine ⟨algebraMap (𝓞 F) (𝓞 E) t, Submonoid.subset_closure ⟨htp, fun r hr => ?_⟩, ?_⟩
    · have : r = algebraMap (𝓞 F) (𝓞 E) t := by
        apply hinj
        rw [hr, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F E]
        exact (hc.fixed _).2 ⟨_, rfl⟩
      rw [this]; exact htp
    · show ((x⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ
        (fun i => ι ((algebraMap (𝓞 F) (𝓞 E) t • w) i)) ∈ latS (F := F) 𝔸 𝒮 Lb
      rw [incl_smul, Matrix.mulVec_smul, ← IsScalarTower.algebraMap_apply, adelstab_incl_C]
      have e2 : levelafC E t = levelafC E t * afsplitEps E v +
          ((1 : E) ⊗ₜ[F] y) * levelafC E d := by
        rw [GlobalTheory.LocDict.eps_eq, levelafC, levelafC, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_add, ← e]
      rw [e2, add_smul, ← smul_smul, ← smul_smul]
      exact add_mem (Submodule.smul_mem _ ⟨_, levelafC_mem (E := E) t⟩ hx)
        (Submodule.smul_mem _ ⟨_, GlobalTheory.LocDict.one_tmul_mem hy⟩ hd)
end GlobalTheory.LatAdLoc
