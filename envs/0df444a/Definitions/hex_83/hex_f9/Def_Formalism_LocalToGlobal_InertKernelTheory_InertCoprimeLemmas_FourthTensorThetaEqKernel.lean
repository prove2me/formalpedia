-- Prove2me | Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:30.701036+00:00
-- url     : https://prove2.me/theorems/83f9b6bd-007b-5bb2-a475-194ed0d8a737
-- title:
--   Fourth Tensor Theta Eq Kernel
-- statement:
--   Definitions and structural lemmas for Fourth Tensor Theta Eq Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FourthTensorThetaEqKernel.lean

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_96.hex_7a.Thm_Formalism_L2_Th1_E_GeneratorMatrix_blk_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
namespace AlgP
section Th0
variable (M : IntermediateField ℚ ℂ)
end Th0
section Tens
open Formalism.L2.Th1.E.GeneratorMatrix (blk blk_apply)
end Tens
section MM
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end MM
end AlgP
end Formalism.L2.KerInert
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
namespace AlgP
section Bridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def cnt {k : ℕ} (f : Fin k → ι) (i : ι) : ℕ := (Finset.univ.filter fun j => f j = i).card
end Bridge
section Uncurry
variable (D : D7) (N N' : ℕ)
def uncL : Formalism.MainNotions.TaylorLogMetric.VC D N N' ≃ₗ[ℂ] (D.what₂.Tau × Fin N' × Fin N → ℂ) where
  toFun z k := z k.1 k.2.1 k.2.2
  invFun w τ i j := w (τ, i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def unc : Formalism.MainNotions.TaylorLogMetric.VC D N N' ≃L[ℂ] (D.what₂.Tau × Fin N' × Fin N → ℂ) := (uncL D N N').toContinuousLinearEquiv
end Uncurry
end AlgP
end Formalism.L2.KerInert
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
namespace AlgP
section Blocks
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
def selM (g : τ → ι) : Matrix τ ι ℂ := fun t k => if k = g t then 1 else 0
end Blocks
section Zero
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Zero
end AlgP
end Formalism.L2.KerInert
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 matH stdH)
namespace AlgP
section Trans
variable {n : Type} [Fintype n] [DecidableEq n]
end Trans
section MMTrans
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end MMTrans
section ZeroTrans
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end ZeroTrans
end AlgP
end Formalism.L2.KerInert
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
namespace AlgP
section Kap
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Kap
end AlgP
end Formalism.L2.KerInert
namespace Formalism.L2.KerInert
namespace AlgP
open NumberField Formalism.BasicNotions Classical
end AlgP
end Formalism.L2.KerInert


