-- Prove2me | Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T02:48:42.382663+00:00
-- url     : https://prove2.me/theorems/31e8c418-2139-5397-979a-48e431248470
-- title:
--   Ne Zero Top
-- statement:
--   Definitions and structural lemmas for Ne Zero Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NeZeroTop.lean

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_06.hex_6a.Def_Formalism_LocalToGlobal_Columns_TwQLevU
import Definitions.hex_3c.hex_63.Def_Formalism_LocalToGlobal_Columns_RecLevelAsm
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_c4.hex_c5.Def_Formalism_LocalToGlobal_Columns_TiedCls
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
namespace GlobalTheory.Mem.Col2.TopCh
section Loc
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}
theorem phi_int (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Valued.v ((algebraMap E (P.adicCompletion E)) (algebraMap (𝓞 E) E r)) ≤ 1 := by

  have h : Valued.v ((algebraMap E (P.adicCompletion E)) (algebraMap (𝓞 E) E r)) =
      P.valuation E (algebraMap (𝓞 E) E r) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := P) _
  rw [h]
  exact HeightOneSpectrum.valuation_le_one (K := E) (v := P) r
theorem phi_lt (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Valued.v ((algebraMap E (P.adicCompletion E)) (algebraMap (𝓞 E) E r)) < 1 ↔ r ∈ P.asIdeal := by
  have h : Valued.v ((algebraMap E (P.adicCompletion E)) (algebraMap (𝓞 E) E r)) =
      P.valuation E (algebraMap (𝓞 E) E r) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := P) _
  rw [h]
  exact HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) (v := P) r
def locLev (P : HeightOneSpectrum (𝓞 E)) (Θ : LevI E K n P) (d : E) : Subgroup (GL (Fin n) (P.adicCompletion E)) :=
  qbU (F := E) P (algebraMap E (P.adicCompletion E)) (phi_int P) (phi_lt P) Θ (algebraMap E (P.adicCompletion E) d)
abbrev iotaP (P : HeightOneSpectrum (𝓞 E)) : ↥(GLint E n P) →* GL (Fin n) (P.adicCompletion E) :=
  qbIota (F := E) P (algebraMap E (P.adicCompletion E))
def locChr (P : HeightOneSpectrum (𝓞 E)) (Θ : LevI E K n P) (d : E) (hd : d ≠ 0) {N : ℕ} (hdN : P.valuation E d ≤ WithZero.exp (-(N : ℤ)))
    (hΘ : ∀ g : ↥(GLint E n P), lqPrinc P N (g : Sp E n ≃ₗ[E] Sp E n) → ∃ h : g ∈ Θ.H, Θ.lam ⟨g, h⟩ = 1) : locLev P Θ d →* Kˣ :=
  qbChr (F := E) P (algebraMap E (P.adicCompletion E)) (phi_int P) (phi_lt P) Θ d hd hdN hΘ
end Loc
section Ad
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K] {n : ℕ}
  {Q : Finset (HeightOneSpectrum (𝓞 E))}
variable (F) in

abbrev rhoP (P : HeightOneSpectrum (𝓞 E)) : GL (Fin n) (AfE F E) →* GL (Fin n) (P.adicCompletion E) := bc (adAt F P)
variable (F) in

def rhoT (P : HeightOneSpectrum (𝓞 E)) (t : GL (Fin n) (AfE F E)) : GL (Fin n) (AfE F E) →* GL (Fin n) (P.adicCompletion E) :=
  (rhoP F P).comp (MulAut.conj t⁻¹).toMonoidHom
def topU (U : Subgroup (GL (Fin n) (AfE F E))) (t : GL (Fin n) (AfE F E)) (Θ : LevQFam E K n Q) (d : Q → E) : Subgroup (GL (Fin n) (AfE F E)) :=
  U ⊓ ⨅ P : Q, (locLev P.1 (Θ P) (d P)).comap (rhoT F P.1 t)
theorem rhoT_mem {U : Subgroup (GL (Fin n) (AfE F E))} {t : GL (Fin n) (AfE F E)} {Θ : LevQFam E K n Q} {d : Q → E}
    {x : GL (Fin n) (AfE F E)} (hx : x ∈ topU U t Θ d) (P : Q) : rhoT F P.1 t x ∈ locLev P.1 (Θ P) (d P) := by
  have hx' : x ∈ U ⊓ ⨅ P : Q, (locLev P.1 (Θ P) (d P)).comap (rhoT F P.1 t) := hx
  exact Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hx').2 P)
def topChi (σ : K →+* ℂ) (U : Subgroup (GL (Fin n) (AfE F E))) (t : GL (Fin n) (AfE F E)) (Θ : LevQFam E K n Q) (d : Q → E) (hd : ∀ P, d P ≠ 0)
    (N : Q → ℕ) (hdN : ∀ P : Q, P.1.valuation E (d P) ≤ WithZero.exp (-(N P : ℤ)))
    (hΘ : ∀ (P : Q) (g : ↥(GLint E n P.1)), lqPrinc P.1 (N P) (g : Sp E n ≃ₗ[E] Sp E n) → ∃ h : g ∈ (Θ P).H, (Θ P).lam ⟨g, h⟩ = 1) :
    topU U t Θ d →* ℂˣ :=
  (∏ P : Q, (Units.map (σ : K →* ℂ)).comp ((locChr P.1 (Θ P) (d P) (hd P) (hdN P) (hΘ P)).comp
    (((rhoT F P.1 t).comp (topU U t Θ d).subtype).codRestrict _ fun x => rhoT_mem x.2 P)))⁻¹
end Ad
instance neZero_top (R : Ranks) : NeZero (R.N R.m) := ⟨by have := N_m_succ R; omega⟩
end GlobalTheory.Mem.Col2.TopCh
end


