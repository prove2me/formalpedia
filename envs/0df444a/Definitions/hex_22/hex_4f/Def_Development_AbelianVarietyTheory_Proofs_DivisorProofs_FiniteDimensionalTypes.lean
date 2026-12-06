-- Prove2me | Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTypes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTypes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:14:45.481481+00:00
-- url     : https://prove2.me/theorems/224fb92c-f3cd-5979-897a-c97d752e9b1d
-- title:
--   Finite Dimensional Types
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Types, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalTypes.lean

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerpEmb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
namespace GlobalTheory.LeviGL
section Group
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {a : ℕ}
def lev (ι : GlobalTheory.CuspRep.GA E a →* GAd σ J) (U : Subgroup (GAd σ J)) (g : GAd σ J) :
    Subgroup (GL (Fin a) (GlobalTheory.CuspRep.Af E)) :=
  U.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (ι.comp (GlobalTheory.CuspRep.finGL E a)))
variable [IsTotallyComplex E]
def types {K : Subgroup (GAd σ J)} (W : Submodule ℂ (K → ℂ)) (ι : GlobalTheory.CuspRep.GA E a →* GAd σ J) (g : GAd σ J)
    (hK : ∀ κ : GlobalTheory.CuspRep.Kinf E a, g⁻¹ * ι (GlobalTheory.CuspRep.infGL E a (Unitary.toUnits κ)) * g ∈ K) :
    Submodule ℂ (GlobalTheory.CuspRep.Kinf E a → ℂ) :=
  W.map (LinearMap.funLeft ℂ ℂ fun κ => ⟨g⁻¹ * ι (GlobalTheory.CuspRep.infGL E a (Unitary.toUnits κ)) * g, hK κ⟩)
end Group
section Good
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def Good (L : Subgroup (GL (Fin a) (GlobalTheory.CuspRep.Af E))) (W₁ : Submodule ℂ (GlobalTheory.CuspRep.Kinf E a → ℂ))
    (ψ : GlobalTheory.CuspRep.Sm E a) : Prop :=
  GlobalTheory.CuspRep.IsAutForm ψ ∧ (∀ l ∈ L, GlobalTheory.CuspRep.finRep E a l ψ = ψ) ∧
    ∀ x, (fun κ : GlobalTheory.CuspRep.Kinf E a => (GlobalTheory.CuspRep.cptRep E a κ ψ).1 x) ∈ W₁
end Good
end GlobalTheory.LeviGL
end


