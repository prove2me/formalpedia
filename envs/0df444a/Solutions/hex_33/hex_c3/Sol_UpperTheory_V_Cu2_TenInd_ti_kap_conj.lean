-- Prove2me | solution 1 for UpperTheory.V.Cu2.TenInd.ti_kap_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T19:04:36.072147+00:00
-- url     : https://prove2.me/submissions/77cdbb6f-967b-4c35-a9e8-7fbe64452fb7

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_f1.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PTenInd
import Theorems.hex_09.hex_c4.Thm_UpperTheory_V_Cu2_TenInd_ti_conj_mat
import Theorems.hex_b0.hex_73.Thm_UpperTheory_V_Cu2_TenInd_ti_shape_on
import Theorems.hex_48.hex_d0.Thm_UpperTheory_V_Cu2_TenInd_ti_shape_off
import Theorems.hex_8b.hex_c7.Thm_UpperTheory_V_Cu2_TenInd_ti_form_off
import Theorems.hex_fe.hex_f2.Thm_UpperTheory_V_Cu2_TenInd_ti_inv
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.TenInd
variable {k : Type} [Field k] {Γ Δ : Type} [Group Γ] [Group Δ]
variable {H : Subgroup Γ} {res : Δ →* Γ} {ρ : Γ →* GL (Fin 2) k} {κ : Δ →* kˣ}
  {Gm T : Γ →* Matrix (Fin 2) (Fin 2) k} {R : Γ →* GL (Fin 4) k} {P : GL (Fin 2) k}
namespace UpperTheory.V.Cu2.TenInd
theorem _root_.solution (hy : TIHyp H res ρ κ Gm T R P) {t : Γ} (ht : t ∉ H) {g g' : Δ}
    (hg' : res g' = t⁻¹ * res g * t) : (κ g' : k) = T (res g) 0 0 - T (res g) 0 1 := by
  have hx := hy.hres g
  obtain ⟨a, ha⟩ : ∃ a, T (res g) 0 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, T (res g) 0 1 = b := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, T t 0 0 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, T t 0 1 = q := ⟨_, rfl⟩
  have hTx : T (res g) = !![a, b; b, a] := by rw [ti_shape_on hy hx, ha, hb]
  have hTt : T t = !![p, q; -q, -p] := by rw [ti_shape_off hy ht, hp, hq]
  have hpq : p ^ 2 - q ^ 2 = 1 := by rw [← hp, ← hq]; exact ti_form_off hy ht
  rw [hy.hkap g', ha, hb, hg', map_mul, map_mul, ti_inv hy ht, hTt, hTx]
  exact ti_conj_mat a b p q hpq
end UpperTheory.V.Cu2.TenInd
