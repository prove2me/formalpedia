-- Prove2me | solution 1 for GlobalTheory.CompModel.evC_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:30:43.287254+00:00
-- url     : https://prove2.me/submissions/a9539d52-1b81-4a29-ae6e-ffb11fce95be

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_ad.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousOnHolomorphicFramedFamily
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsHolomorphicFamily
import Definitions.hex_ac.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIdempotentWeightZeroSectionOfComponent
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IdemMulMemCusp
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_CompModel_exists_frame_iff
import Theorems.hex_68.hex_47.Thm_GlobalTheory_Reg_IdemCusp_isIdemFn_of_isSec
import Theorems.hex_ed.hex_4a.Thm_GlobalTheory_Reg_IdemCusp_laU_zero
import Theorems.hex_a3.hex_1f.Thm_GlobalTheory_Reg_IdemCusp_rdU_mul
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Reg_exists_idem_section
import Theorems.hex_3c.hex_45.Thm_GlobalTheory_Reg_sec_eq_zero_of_generic_values
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
theorem solution {U : Formalism.L2.PjFree.Unf Xo c σ r} (hU : Formalism.L2.PjFree.IsUnf U) {h : GenFrEx Xo c}
    {k : U.Comp} {Z : Comp Xo c} (hk : CarriesGeneric U h k Z) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c}
    (hf : f ∈ sec Xo c a n) : evC h Z f = 0 ↔ ∀ x ∈ (U.X k).dom, Formalism.L2.PjFree.rdU U f k x = 0 := by
  obtain ⟨x₀, hx₀, hiff⟩ := exists_frame_iff hk
  refine ⟨fun h0 x hx => ?_, fun h0 => (hiff a n f hf).2 (h0 x₀ hx₀)⟩
  obtain ⟨hL, -, -, hA⟩ := evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨χ, hχ, hi, h1, hz⟩ := exists_idem_section E H Dw l Xo c hL h (hA h) Z
  have hmul : ∀ Z' : Comp Xo c, evC h Z' (χ * f) = evC h Z' χ * evC h Z' f := fun Z' => by
    simp only [evC, evR, evalAt_mul]
  have hχf : χ * f = 0 := by
    refine sec_eq_zero_of_generic_values E H Dw l Xo c hL h (hA h) _ _ _ (sec_mul Xo c 0 a 0 n hχ hf) fun Z' => ?_
    rw [hmul]
    by_cases hZ : Z' = Z
    · rw [hZ, h0, mul_zero]
    · rw [hz Z' hZ, zero_mul]
  have hD : Dom (E := E) 0 0 := ⟨fun τ _ _ _ => le_rfl, Even.zero⟩
  have hs := hU.2.2.2.2.1 0 0 hD χ hχ k
  rw [IdemCusp.laU_zero] at hs
  have hid : IdemCusp.IsIdemFn (U.X k) (Formalism.L2.PjFree.rdU U χ k) := by
    refine IdemCusp.isIdemFn_of_isSec _ hs ?_
    have := congrFun (IdemCusp.rdU_mul U χ χ) k
    rw [hi] at this
    exact this.symm
  have hT : Set.MapsTo (Formalism.L2.PjFree.rdU U χ k) (U.X k).dom ({0, 1} : Set ℂ) := by
    intro s hs
    rcases hid.1 _ hs with h | h <;> simp [h]
  have hc := (GlobalTheory.frames_isConnected E r (U.X k)).isPreconnected.constant_of_mapsTo
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete hid.2.1.continuousOn hT hx hx₀
  have hne : Formalism.L2.PjFree.rdU U χ k x ≠ 0 := by
    rw [hc]
    intro h2
    rw [← hiff 0 0 χ hχ, h1] at h2
    exact one_ne_zero h2
  have hp := congrFun (congrFun (IdemCusp.rdU_mul U χ f) k) x
  rw [hχf, map_zero] at hp
  exact (mul_eq_zero.1 hp.symm).resolve_left hne
