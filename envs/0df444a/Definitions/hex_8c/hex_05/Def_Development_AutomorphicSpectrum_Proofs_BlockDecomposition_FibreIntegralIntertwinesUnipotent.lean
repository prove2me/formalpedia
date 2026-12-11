-- Prove2me | Definitions.hex_8c.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralIntertwinesUnipotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralIntertwinesUnipotent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T05:35:31.23296+00:00
-- url     : https://prove2.me/theorems/8c0589fd-b315-5671-9475-22fe1f6b1698
-- title:
--   Fibre Integral Intertwines Unipotent
-- statement:
--   Definitions and structural lemmas for Fibre Integral Intertwines Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FibreIntegralIntertwinesUnipotent.lean

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one


set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibQ
section Abstract
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def mulVecHomeo {t : ℕ} (w : GL (Fin t) k) : (Fin t → k) ≃ₜ (Fin t → k) where
  toFun v := (w : Matrix (Fin t) (Fin t) k).mulVec v
  invFun v := ((w⁻¹ : GL (Fin t) k) : Matrix (Fin t) (Fin t) k).mulVec v
  left_inv v := by
    show ((w⁻¹ : GL (Fin t) k) : Matrix (Fin t) (Fin t) k).mulVec ((w : Matrix (Fin t) (Fin t) k).mulVec v) = v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  right_inv v := by
    show (w : Matrix (Fin t) (Fin t) k).mulVec (((w⁻¹ : GL (Fin t) k) : Matrix (Fin t) (Fin t) k).mulVec v) = v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id
  continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id
end Abstract
section Group
variable (k : Type) [Field k]
end Group
section Rep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end Rep
end GlobalTheory.CompanionTheory.BZPsiPG.FibQ
end


