-- Prove2me | Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:08:27.376982+00:00
-- url     : https://prove2.me/theorems/f8f8518a-57aa-5e47-843f-bcde6489d430
-- title:
--   Kap Det
-- statement:
--   Definitions and structural lemmas for Kap Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapDet.lean

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_67.hex_a4.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexNeZeroOfNsmulMem
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_b1.hex_0f.Thm_PI_KerExtCWork_extC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual dualLat altE)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
section Gen
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def Good (p : ℕ) (Lt : AddSubgroup V) (T : V →ₗ[ℂ] V) (x : V) : Prop := ∃ k : ℕ, ¬ p ∣ k ∧ (k : ℂ) • T x ∈ Lt
end Gen
section Det
variable {m : Type} [Fintype m] [DecidableEq m]
end Det
section Ext
variable (D : D7)
abbrev Ix : Type := Fin 4 × D.what₂.Tau
def fK : D.host.K →+* ℂ := D.host.φ₀.comp (algebraMap D.host.K D.host.E)
def vec (v : Ix D → D.host.K) : Ix D → ℂ := fun w => fK D (v w)
def extC (f : (Ix D → D.host.K) →ₗ[D.host.K] (Ix D → D.host.K)) : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ) :=
  Matrix.toLin' ((LinearMap.toMatrix' f).map (fK D))
end Ext
section Cmp
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
end Cmp
end Formalism.L2.Ker.KS


