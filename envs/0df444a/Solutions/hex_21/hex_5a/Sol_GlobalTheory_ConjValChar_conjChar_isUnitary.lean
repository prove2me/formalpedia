-- Prove2me | solution 1 for GlobalTheory.ConjValChar.conjChar_isUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:11:40.928477+00:00
-- url     : https://prove2.me/submissions/f3624e2a-15ce-4b8f-8709-4927c4a95038

import Mathlib
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjugateCmValueCharacterPermutedWeight
import Theorems.hex_ca.hex_45.Thm_GlobalTheory_ConjValChar_norm_infChar
import Theorems.hex_ce.hex_52.Thm_GlobalTheory_ConjValChar_conjChar_apply
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_c4.hex_d9.Thm_Formalism_L2_Host_CharEx_isUnitary_of_unitIdeles
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_fe.hex_67.Thm_GlobalTheory_HeckeFin_finite_order
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_HeckeVal_finite_order
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_b1.hex_c4.Thm_GlobalTheory_NormSum_UnramHecke_norm_infChar
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CMVal
open GlobalTheory GlobalTheory.ConjValChar
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CMVal
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
variable [IsCMField E] {φ : I → E →+* ℂ} {σ : ℂ ≃+* ℂ} {p : Equiv.Perm I} {hp : ∀ i x, σ (φ i x) = φ (p i) x}
  {χ : HChar E} {m : I → ℤ} {hχ : HasInf χ φ m}
namespace GlobalTheory.ConjValChar
theorem _root_.solution : (conjChar φ σ p hp χ m hχ).IsUnitary := by
  refine Formalism.L2.Host.CharEx.isUnitary_of_unitIdeles _ fun u hu => ?_
  rw [conjChar_apply, Units.val_mul, norm_mul, norm_infChar, one_mul, conjFin_apply]
  obtain ⟨n, hn, h⟩ := GlobalTheory.HeckeFin.finite_order E χ (GlobalTheory.Mem.Chr.finPartI E u) (fun _ => rfl) (fun v => hu v)
  have h2 : (σ ((χ.1 (GlobalTheory.Mem.Chr.finPartI E u) : ℂˣ) : ℂ)) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h3
end GlobalTheory.ConjValChar
