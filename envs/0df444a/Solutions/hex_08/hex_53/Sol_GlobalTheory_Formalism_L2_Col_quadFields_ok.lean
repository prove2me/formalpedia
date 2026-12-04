-- Prove2me | solution 1 for GlobalTheory.Formalism.L2.Col.quadFields_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:36:19.852659+00:00
-- url     : https://prove2.me/submissions/a2dc9576-b10c-464e-a15a-3b91e2af981c

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits
namespace GlobalTheory.Formalism.L2.Col
theorem _root_.solution (K : Type) [Field K] [NumberField K] [IsCMField K] (hK : Module.finrank ℚ K = 2) :
    (quadFields K).Ok := by
  have hne : RingHom.id K ≠ (quadFields K).embBar () := fun h =>
    IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x => (RingHom.congr_fun h x).symm)
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  refine
    { realF := inferInstanceAs (IsTotallyReal ℚ)
      rankE := hK
      star_F := fun x => ?_
      conjE := fun φ x => IsCMField.complexEmbedding_complexConj K φ x
      cplxE := inferInstanceAs (IsTotallyComplex K)
      emb_star := fun _ _ => rfl
      card_Tau := ?_
      emb_inj := fun _ _ _ => rfl
      emb_ne := fun _ _ => hne
      emb_all := fun φ => ⟨(), ?_⟩
      cplxK := inferInstanceAs (IsTotallyComplex K)
      normalK := inferInstanceAs (Normal ℚ K)
      conjK := ⟨Classical.arbitrary (K →+* ℂ), fun x => IsCMField.complexEmbedding_complexConj K _ x⟩
      quad := ?_ }
  · exact map_ratCast (IsCMField.complexConj K) x
  · show Fintype.card Unit = Module.finrank ℚ ℚ
    simp
  · classical
    by_contra hφ
    push Not at hφ
    have hc : Fintype.card (K →+* K) ≤ 2 := by
      rw [Fintype.card_congr (RingHom.equivRatAlgHom (R := K) (S := K)), ← hK]
      exact AlgHom.card_le
    have h3 : ({φ, RingHom.id K, (quadFields K).embBar ()} : Finset (K →+* K)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hφ.1, hφ.2, hne, rfl⟩
    have := Finset.card_le_univ ({φ, RingHom.id K, (quadFields K).embBar ()} : Finset (K →+* K))
    omega
  · let e : (quadFields K).Kq ≃+* K :=
      RingEquiv.ofBijective (quadFields K).Kq.subtype ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ _ => rfl⟩, rfl⟩⟩
    rw [← hK]
    exact (AlgEquiv.ofRingEquiv (R := ℚ) (f := e) (fun r => map_ratCast e r)).toLinearEquiv.finrank_eq
end GlobalTheory.Formalism.L2.Col
