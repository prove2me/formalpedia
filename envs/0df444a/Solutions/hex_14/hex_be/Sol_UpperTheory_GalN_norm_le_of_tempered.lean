-- Prove2me | solution 1 for UpperTheory.GalN.norm_le_of_tempered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:43:46.137695+00:00
-- url     : https://prove2.me/submissions/92e9d039-13dc-4ca6-9841-605abc68e3bb

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
import Theorems.hex_36.hex_01.Thm_UpperTheory_GalN_absSpace_disj
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_7a.hex_98.Thm_GlobalTheory_LocalInv_norm_le_of_isPurePair
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV
import Theorems.hex_4f.hex_66.Thm_GlobalTheory_WeilDeligne_WDRep_Tempered_norm_eq_one
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_WeilM_IsUnitaryOn_norm_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
namespace UpperTheory.GalN
theorem _root_.solution {t : WD h} (ht : t.tempered) {φ : Weil h} (hφ : deg φ = 1) {β : ℂ} (hβ : β ∈ t.eig φ) :
    ((normV w : ℕ) : ℝ) ^ (-(((t.lpDim : ℝ) - 1) / 2)) ≤ ‖β‖ ∧ ‖β‖ ≤ ((normV w : ℕ) : ℝ) ^ (((t.lpDim : ℝ) - 1) / 2) ∧
      (t.mono0 → ‖β‖ = 1) := by
  induction t using WD.ind with
  | hP n b =>
    rw [WD.eig, WD.charPol_mk] at hβ
    rw [WD.tempered_mk] at ht
    rw [WD.lpDim_mk, WD.monodromyZero_ofWeilDeligneRepClass_iff]
    have hev : End.HasEigenvalue (b.ρ φ) β :=
      (End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr ((mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hβ)
    have hq : (1 : ℝ) < ((normV w : ℕ) : ℝ) := by exact_mod_cast one_lt_normV w
    have k := GlobalTheory.LocalInv.norm_le_of_isPurePair hq b.nilpotent (ht φ hφ) hev
    refine ⟨k.1, k.2, fun m => ?_⟩
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    exact absSpace_disj (Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem rfl hv.1))
      (by rw [ht.norm_eq_one m hφ]; trivial) hv.2
end UpperTheory.GalN
