-- Prove2me | Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
-- name    : Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:02.118626+00:00
-- url     : https://prove2.me/theorems/0ee40ed1-ca0b-561b-ba18-32afcdc36f16
-- title:
--   Model Conjugation
-- statement:
--   Definitions and structural lemmas for Model Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ModelConjugation.lean

import Mathlib
import Definitions.hex_2b.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DiscreteSeriesHolds
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_82.hex_2d.Thm_PI_ZuckTensorWork_Cj_mk_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace ComplexConjugate
namespace Formalism.IndefR.ModelConjugation
open PI.ZuckTensorWork
variable {n : ℕ}
def toCj (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : H ≃ₗᵢ⋆[ℂ] Cj H where
  toFun := Cj.mk
  invFun := Cj.un
  map_add' _ _ := rfl
  map_smul' c x := Cj.mk_smul c x
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl
def Rm (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if j = Fin.rev i then 1 else 0
section Rec
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
def ModelConjAt (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (M : Formalism.IndefR.Mult.DSModel V S) (v : NumberField.InfinitePlace X.B.I.F)
    (τ : D.what₂.Tau) (A : Matrix (Fin V.rank) (Fin X.B.I.n) ℂ) (A' : Matrix (Fin X.B.I.n) (Fin V.rank) ℂ) : Prop :=
  ∃ U : X.B.H v ≃ₗᵢ⋆[ℂ] M.H τ,
    (∀ m ∈ Formalism.MainNotions.S.UJset (X.B.I.ε v), ∀ x, U (X.B.σ v m x) = M.σ τ (A * m * A') (U x)) ∧
    U (X.B.w v) ∈ M.sm τ ∧ ‖U (X.B.w v)‖ = 1
end Rec
end Formalism.IndefR.ModelConjugation


