-- Prove2me | Definitions.hex_05.hex_69.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_RecurrenceBaseChange_RecSpehQuot
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_RecurrenceBaseChange_RecSpehQuot
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:06:08.465481+00:00
-- url     : https://prove2.me/theorems/0569c005-d735-5f5b-9e4a-0d1f3eb91aaf
-- title:
--   Rec Speh Quot
-- statement:
--   Definitions and structural lemmas for Rec Speh Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/RecurrenceBaseChange/RecSpehQuot.lean

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecT
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProductSpehSatake
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsSpehProduct
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace PositivityTheory.UdReth
def TempCsd (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop :=
  ∀ (a : ℕ) (P : CuspSub E a), 1 ≤ a → P.IsCsd →
    (∀ τ : E →+* ℂ, ∃ m : Multiset ℂ, P.HasInfChar τ m ∧ m.Nodup) →
    (∃ f : ℂ, ∀ τ m, P.HasInfChar τ m → ∀ z ∈ m, ∃ k : ℤ, z = f + k) →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin a) (w.adicCompletion E))), P.IsLocComp w σ →
      IsTemperedGL σ.ρ
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
def RecSpehT (rc : RecMap A) : Prop :=
  ∀ (w : PlE H) (a d n : ℕ) (h : ∑ _ : Fin d, a = n) (σ : LocIrr w a) (σ' : LocIrr w n),
    IsTemperedGL σ.ρ → IsSpehQuot h σ σ' →
    rc w n σ' = lpSumList ((List.range d).map fun k : ℕ => A.lpTw (rc w a σ) (((d : ℝ) - 1) / 2 - k))
end PositivityTheory.UdReth
end


