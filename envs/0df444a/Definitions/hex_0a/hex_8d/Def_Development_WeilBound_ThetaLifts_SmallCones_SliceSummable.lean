-- Prove2me | Definitions.hex_0a.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceSummable
-- name    : Development_WeilBound_ThetaLifts_SmallCones_SliceSummable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:39:27.029487+00:00
-- url     : https://prove2.me/theorems/0a8dd351-6e32-5442-8fba-dd0579d13ba8
-- title:
--   Slice Summable
-- statement:
--   Definitions and structural lemmas for Slice Summable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SliceSummable.lean

import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_28.hex_12.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpSum
import Theorems.hex_65.hex_ed.Thm_PositivityTheory_ThKCT_rho_add
import Theorems.hex_bb.hex_46.Thm_PositivityTheory_ThKCT_rho_smul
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
namespace PositivityTheory.ThKCT
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {M : Model σ X W} {M₁ : Model σ X₁ W₁} {ι : Matrix (Fin n) (Fin n₁) E} {ι' : Matrix (Fin d) (Fin d₁) E}
  {I : Set (Ten F E n d)} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁} {u z : Fin m → Matrix (Fin n) (Fin d) E}
def rhoL (B : Base F E) (M : Model σ X W) (w : Ten F E n d) : Fn F n d →ₗ[ℂ] Fn F n d where
  toFun := M.co.rho B.ψ w
  map_add' := rho_add _ _ _
  map_smul' := rho_smul _ _ _
end PositivityTheory.ThKCT


