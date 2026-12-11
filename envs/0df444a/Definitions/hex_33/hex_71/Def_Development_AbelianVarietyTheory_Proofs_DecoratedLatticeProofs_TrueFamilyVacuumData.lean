-- Prove2me | Definitions.hex_33.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyVacuumData
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyVacuumData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:10:25.907413+00:00
-- url     : https://prove2.me/theorems/3371a1f2-78ae-5a6f-8c3e-c71c854312ca
-- title:
--   True Family Vacuum Data
-- statement:
--   Definitions and structural lemmas for True Family Vacuum Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueFamilyVacuumData.lean

import Mathlib
import Definitions.hex_dc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqLatFrameOfIsSDFrame
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointComponentMemSpanOfLatticeGenerators
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopReadOfTrueQ
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormalFramesAndBasePointSplitPlace
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoeLatFrameOfEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.XGeoStd.Frames
open GlobalTheory.SymBridge GlobalTheory.FinPl GlobalTheory.Fam.Inhab
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.XGeoStd.Frames
namespace GlobalTheory.XGeoStd.Frames
open GlobalTheory.SymBridge GlobalTheory.FinPl GlobalTheory.Fam.Inhab
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def diagFr {N : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ≃ Fin N) (d : Y → k) (hd : ∀ y, d y ≠ 0) :
    GlobalTheory.LocMod.Frame k N Y where
  β := (stdFr k e).β * Matrix.diagonal d
  γ := Matrix.diagonal (fun y => (d y)⁻¹) * (stdFr k e).γ
  βγ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d), Matrix.diagonal_mul_diagonal,
      show (fun y => d y * (d y)⁻¹) = fun _ => (1 : k) from funext fun y => mul_inv_cancel₀ (hd y),
      Matrix.diagonal_one, Matrix.one_mul, (stdFr k e).βγ]
  γβ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (stdFr k e).γ, (stdFr k e).γβ, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      show (fun y => (d y)⁻¹ * d y) = fun _ => (1 : k) from funext fun y => inv_mul_cancel₀ (hd y), Matrix.diagonal_one]
variable {B : GlobalTheory.Mem.Base} {X : GlobalTheory.Mem.PreX B.toPre}
end GlobalTheory.XGeoStd.Frames
namespace GlobalTheory.XGeoStd.Frames
end GlobalTheory.XGeoStd.Frames
namespace GlobalTheory.XGeoStd.Frames
end GlobalTheory.XGeoStd.Frames


