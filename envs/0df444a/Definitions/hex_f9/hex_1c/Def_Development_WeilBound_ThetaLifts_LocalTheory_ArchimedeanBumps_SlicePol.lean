-- Prove2me | Definitions.hex_f9.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SlicePol
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SlicePol
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:53:26.239013+00:00
-- url     : https://prove2.me/theorems/f91c42f3-6b4c-5f83-9c0e-9cbdc450a5c1
-- title:
--   Slice Pol
-- statement:
--   Definitions and structural lemmas for Slice Pol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SlicePol.lean

import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF GlobalTheory.RealLift GlobalTheory.FockAlg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
section Geo
variable {ε ε' : AE F E} {x y : Fin n → AE F E} {x' y' : Fin d → AE F E} {ι : Matrix (Fin n) (Fin n₁) (AE F E)}
  {ι' : Matrix (Fin d) (Fin d₁) (AE F E)}
end Geo
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
  {u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)} {ei ev}
end PositivityTheory.ThKG.Loc.Bump
end


