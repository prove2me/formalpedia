-- Prove2me | Definitions.hex_4a.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_NewtonThorneSym
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_NewtonThorneSym
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:38.803006+00:00
-- url     : https://prove2.me/theorems/4a02e105-afa2-55b2-ba1c-fc45a024e1c9
-- title:
--   Newton Thorne Sym
-- statement:
--   Definitions and structural lemmas for Newton Thorne Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/NewtonThorneSym.lean

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_56.hex_2f.Thm_Formalism_GaloisIrreducibility_irred
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Sd
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Lit
def NewtonThorneSym : Prop :=
  ∀ π : TR.CuspSub ℚ 2, π.IsRegAlg → (∀ χ : HChar ℚ, χ ≠ 1 → ¬ π.Iso (π.twist χ)) → ∀ n : ℕ, 1 ≤ n →
    ∃ P : TR.CuspSub ℚ (n + 1), P.IsRegAlg ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (w : HeightOneSpectrum (𝓞 ℚ)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
        (rc : IrrGL (w.adicCompletion ℚ) → WD h), IsRec h rc →
        ∀ (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ))) (τ : SmIrr (GL (Fin (n + 1)) (w.adicCompletion ℚ))),
          π.IsLocComp w σ → P.IsLocComp w τ →
          ((rc (IrrGL.of σ.ρ σ.smooth σ.irred)).mono0 → (rc (IrrGL.of τ.ρ τ.smooth τ.irred)).mono0) ∧
          ∀ (s : Weil h) (a b : ℂ), (rc (IrrGL.of σ.ρ σ.smooth σ.irred)).charPol s = (X - C a) * (X - C b) →
            (rc (IrrGL.of τ.ρ τ.smooth τ.irred)).charPol s = ∏ i ∈ Finset.range (n + 1), (X - C (a ^ (n - i) * b ^ i))
def NonCM : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (ρ : G ℚ Ω →* GL (Fin 2) (Qbar l))
    (π : TR.CuspSub ℚ 2), Continuous ρ → AttR ι ρ π → IrrOpen ρ → ∀ χ : HChar ℚ, χ ≠ 1 → ¬ π.Iso (π.twist χ)
def SymSat : Prop :=
  ∀ π : TR.CuspSub ℚ 2, π.IsRegAlg → (∀ χ : HChar ℚ, χ ≠ 1 → ¬ π.Iso (π.twist χ)) → ∀ n : ℕ, 1 ≤ n →
    ∃ P : TR.CuspSub ℚ (n + 1), P.IsRegAlg ∧ ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite, ∃ α β : ℂˣ, π.HasSat w {α, β} ∧
      P.HasSat w ((Finset.range (n + 1)).val.map fun i => α ^ (n - i) * β ^ i)
def AdAutQ : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (ρ : G ℚ Ω →* GL (Fin 2) (Qbar l)),
    Continuous ρ → IsAutR ι ρ → IrrOpen ρ → IsAutR ι (tw (ad0 ρ) (cycBar ℚ Ω l)⁻¹)
def SymmetricCubeAutomorphyOverRationals : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (ρ : G ℚ Ω →* GL (Fin 2) (Qbar l)),
    Continuous ρ → IsAutR ι ρ → IrrOpen ρ → IsIrr (sym3 ρ) → IsAutR ι (sym3 ρ)
end UpperTheory.V.Lit


