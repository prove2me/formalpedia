-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.heisenberg_target_point_central_conj_embedded_anisotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:31:19.748343+00:00
-- url     : https://prove2.me/submissions/1a0cc192-bb7b-4635-bf72-5051df631649

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_0c.hex_cc.Thm_GlobalTheory_MixPer_JacHom_symplOH_mt_right
import Theorems.hex_af.hex_9c.Thm_GlobalTheory_MixPer_JacHom_witt_embedded_anisotropic_fixes_adjoint_inclusion
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_84.hex_c7.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_projAnisotropic_anisotropicEmbedding
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_MixModel_actO_eq
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution (n : GA D T) (g : GA D T₀) :
    ptT d S y (d.emb0 g * n * (d.emb0 g)⁻¹) = actO S T₀ 1 g (ptT d S y n) ∧
      cenT d S y (d.emb0 g * n * (d.emb0 g)⁻¹) = cenT d S y n := by
  have hinv : (d.emb0 g * n * (d.emb0 g)⁻¹)⁻¹ = d.emb0 g * n⁻¹ * (d.emb0 g)⁻¹ := by group
  have he : mt T (d.emb0 g)⁻¹ ⬝ d.incAdj S y = d.incAdj S y := by rw [← map_inv]; exact witt_embedded_anisotropic_fixes_adjoint_inclusion d S y _
  have hm : mt T (d.emb0 g * n * (d.emb0 g)⁻¹)⁻¹ ⬝ d.incAdj S y = mt T (d.emb0 g) ⬝ (mt T n⁻¹ ⬝ d.incAdj S y) := by
    rw [hinv, mt_mul, mt_mul, Matrix.mul_assoc, he, Matrix.mul_assoc]
  constructor
  · rw [ptT, hm, ← Matrix.mul_assoc d.p0, d.wittDecomp_projAnisotropic_anisotropicEmbedding, actO_eq, inv_one, mt_one, Matrix.mul_one, ptT, Matrix.mul_assoc]
  · rw [cenT, hm, symplOH_mt_right, ← map_inv, witt_embedded_anisotropic_fixes_adjoint_inclusion, cenT]
end GlobalTheory.MixPer.JacHom
