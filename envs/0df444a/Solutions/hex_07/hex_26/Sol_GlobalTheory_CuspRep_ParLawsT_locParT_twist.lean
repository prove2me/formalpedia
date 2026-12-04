-- Prove2me | solution 1 for GlobalTheory.CuspRep.ParLawsT.locParT_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:12.914488+00:00
-- url     : https://prove2.me/submissions/5ed003a5-500e-423f-a450-7d5d5d231ae2

import Mathlib
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsLocEqOfIsLocComp
import Theorems.hex_36.hex_50.Thm_GlobalTheory_CuspRep_ParLawsT_locParT_eq_of_isLocComp
import Theorems.hex_be.hex_b1.Thm_GlobalTheory_CuspRep_ParLawsT_cls_loc_eq_of_isLocComp
import Theorems.hex_ea.hex_cc.Thm_GlobalTheory_CuspRep_ParLawsT_locParT_ofChar_eq
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_CuspRep_LocEx_exists_isLocComp
import Theorems.hex_43.hex_79.Thm_GlobalTheory_CuspRep_ParLawsT_isRecT_locRecT
import Theorems.hex_a1.hex_5b.Thm_GlobalTheory_LocGL_IrrGL_tw_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CuspRep.ParLawsT
theorem _root_.solution : ∀ (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hT : UpperTheory.Zero.LLC.RecTExists) (E Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) (π : CG E a) (χ : HChar E) (h : IsPlaceOver A w), UpperTheory.Zero.LLC.Good (⟨a, ParLaws.toCl (π.loc w)⟩ : IrrGL (w.adicCompletion E)) → locParT hT (π.twist χ) h = (locParT hT π h).lpChar (locParT hT (CG.ofChar χ) h) := by
  intro hF hT E Ω _ _ _ _ _ _ A w a π χ h hg
  induction π using Quotient.inductionOn with | _ π =>
  obtain ⟨σ, hσ, -⟩ := LocEx.exists_isLocComp hF E a π w
  obtain ⟨_, _, H⟩ := isRecT_locRecT hT h
  have hg' : UpperTheory.Zero.LLC.Good (cls (ParLaws.toRep σ)) := cls_loc_eq_of_isLocComp hσ ▸ hg
  refine (locParT_eq_of_isLocComp hT (hσ.twist χ) h).trans ?_
  rw [locParT_ofChar_eq, show locParT hT (Quotient.mk _ π) h = _ from locParT_eq_of_isLocComp hT hσ h, ← H.twist _ _ _ hg']
  exact congrArg _ (IrrGL.tw_of σ.ρ σ.smooth σ.irred _ _).symm
end GlobalTheory.CuspRep.ParLawsT
