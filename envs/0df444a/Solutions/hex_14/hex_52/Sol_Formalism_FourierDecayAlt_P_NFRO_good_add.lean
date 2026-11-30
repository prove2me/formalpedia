-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.good_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:58:56.97555+00:00
-- url     : https://prove2.me/submissions/c198cc10-7bc5-4f1c-8a57-6c68b793dbca

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_0b.hex_9a.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_congr
import Theorems.hex_72.hex_a8.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_add_left
import Theorems.hex_ac.hex_f7.Thm_Formalism_FourierDecayAlt_P_NFRO_wirt_add
import Theorems.hex_be.hex_4e.Thm_Formalism_FourierDecayAlt_P_NFRO_isOpen_U
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_97.hex_6a.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_isOpen_U
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (T : Module.End ℂ (RadSp k r z z' π π')) (a b : ℂ)
variable {T a b}
namespace Formalism.FourierDecayAlt.P.NFRO
theorem _root_.solution {f g : ℂ → ℂ} (hf : Good T a b f) (hg : Good T a b g) : Good T a b (fun ζ => f ζ + g ζ) := by
  refine ⟨hf.1.add hg.1, fun Φ Ψ h => ?_⟩
  let Ψf : RadSp k r z z' π π' := ⟨mulZ k r z z' f Φ, mulZ_mem hf.1 Φ.2⟩
  let Ψg : RadSp k r z z' π π' := ⟨mulZ k r z z' g Φ, mulZ_mem hg.1 Φ.2⟩
  have hΨ : Ψ = Ψf + Ψg := Subtype.ext (by rw [h, mulZ_add_left]; rfl)
  have hL : Set.EqOn (fun ζ => a * dZ (fun ζ => f ζ + g ζ) ζ + b * dZb (fun ζ => f ζ + g ζ) ζ)
      (fun ζ => (a * dZ f ζ + b * dZb f ζ) + (a * dZ g ζ + b * dZb g ζ))
      {ζ | Tz k r z * Tz k r z' < Complex.normSq ζ} := by
    intro w hw
    have hfd := (hf.1.differentiableOn (by simp)).differentiableAt (isOpen_U.mem_nhds hw)
    have hgd := (hg.1.differentiableOn (by simp)).differentiableAt (isOpen_U.mem_nhds hw)
    simp only [(wirt_add hfd hgd).1, (wirt_add hfd hgd).2]
    ring
  rw [hΨ, map_add, Submodule.coe_add, hf.2 Φ Ψf rfl, hg.2 Φ Ψg rfl, mulZ_congr hL]
  simp only [mulZ_add_left]
  abel
end Formalism.FourierDecayAlt.P.NFRO
