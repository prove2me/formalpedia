-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.SumParam.wdOf_sumRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:06:52.258926+00:00
-- url     : https://prove2.me/submissions/7ad97067-fcbb-44ca-9a2a-43f23fd6b31c

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_52.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepSumRepAwayFromLHost
import Theorems.hex_57.hex_fe.Thm_GlobalTheory_WeilDeligne_SumParam_eqv_toEndC
import Theorems.hex_bf.hex_c2.Thm_GlobalTheory_WeilDeligne_SumParam_isMonodromy_sum
import Theorems.hex_64.hex_0d.Thm_GlobalTheory_WeilDeligne_SumParam_wdMat_sum
import Theorems.hex_4f.hex_d0.Thm_GlobalTheory_WeilDeligne_SumParam_isFrobSS_sum
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_WeilDeligne_exists_isFrobSS
import Theorems.hex_ba.hex_cb.Thm_GlobalTheory_WeilDeligne_exists_isMonodromy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SumParam
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {a b : ℕ}
namespace GlobalTheory.WeilDeligne.SumParam
theorem _root_.solution (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ)
    (ρ : G E Ω →* GL (Fin a) (Qbar l)) (ρ' : G E Ω →* GL (Fin b) (Qbar l))
    (hc : Continuous fun g => ((ρ g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)))
    (hc' : Continuous fun g => ((ρ' g : GL (Fin b) (Qbar l)) : Matrix (Fin b) (Fin b) (Qbar l))) :
    wdOf h hl ι (Formalism.MainNotions.SumRepresentations.At.sumRep ρ ρ') = (wdOf h hl ι ρ).lpSum (wdOf h hl ι ρ') := by
  have ht := isTameChar_tameL h hl
  obtain ⟨N, hN⟩ := exists_isMonodromy h hl ht hc
  obtain ⟨N', hN'⟩ := exists_isMonodromy h hl ht hc'
  have hS := isMonodromy_sum hN hN'
  obtain ⟨x, hx⟩ := hN.exists_isFrobSS hl ht (deg_frob (h := h)) ι
  obtain ⟨y, hy⟩ := hN'.exists_isFrobSS hl ht (deg_frob (h := h)) ι
  obtain ⟨z, hz⟩ := hS.exists_isFrobSS hl ht (deg_frob (h := h)) ι
  rw [IsWDOf.wdOf_eq hl ⟨_, ht, _, deg_frob, N, x, hN, hx, rfl⟩,
    IsWDOf.wdOf_eq hl ⟨_, ht, _, deg_frob, N', y, hN', hy, rfl⟩,
    IsWDOf.wdOf_eq hl ⟨_, ht, _, deg_frob, _, z, hS, hz, rfl⟩, WD.lpSum_mk]
  refine (WD.sound ((isFrobSS_sum hx hy).iso hz (eqv a b) (fun g v => ?_) fun v => ?_)).symm
  · rw [wdMat_sum deg_frob hN.1 hN'.1]
    exact eqv_toEndC ι _ _ v
  · exact eqv_toEndC ι _ _ v
end GlobalTheory.WeilDeligne.SumParam
