-- Prove2me | solution 1 for GlobalTheory.ThK.GLTwo.IsHypPlane.mem_unip_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:43:58.733549+00:00
-- url     : https://prove2.me/submissions/8fa99d7b-db84-4a5b-a0fc-30f7fe48381a

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Theorems.hex_70.hex_5d.Thm_GlobalTheory_Cusp_IsoFlag_mem_unip_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_StdPar_unip_singleton
import Theorems.hex_58.hex_b3.Thm_GlobalTheory_UnipCocptForm_mem_unip_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GLTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.GLTwo
namespace IsHypPlane
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} {H : Plane E n n₁} {W : Spc F E n}
    {W₁ : Spc F E n₁} (h : IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (hd : W₁.J.det ≠ 0) {c : E}
    (hc : c ≠ 0) {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E} (hW : IsWittFrame σ (c • W.J.map σ) X Y) (h0 : 0 < r)
    (hX : ∀ k, X k ⟨0, h0⟩ = H.x k) (g : UA σ W.J) :
    g ∈ unip σ W H ↔ toGAd hσ W.J hc g ∈ GlobalTheory.StdPar.unip σ (c • W.J.map σ) X {⟨0, h0⟩} := by
  rw [GlobalTheory.StdPar.unip_singleton hW, GlobalTheory.UnipCocptForm.mem_unip_iff σ hσ W W₁.J H hsk h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2 hd c hc g]
  have e : GlobalTheory.StdPar.initCols X ⟨0, h0⟩ = Matrix.of fun i (_ : Fin 1) => H.x i := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hX i
  rw [e]
end IsHypPlane
end GlobalTheory.ThK.GLTwo
