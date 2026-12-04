-- Prove2me | Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:56:04.987073+00:00
-- url     : https://prove2.me/theorems/977b3578-1cd4-53a7-b791-b8b0fa7c0cd2
-- title:
--   Pi Inf Unit Ne
-- statement:
--   Definitions and structural lemmas for Pi Inf Unit Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/PiInfUnitNe.lean

import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Theorems.hex_21.hex_a0.Thm_Formalism_BasicNotions_Host_MuCond_even_im_hermitian_sub
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_db.hex_65.Thm_PositivityTheory_KReal_Delta_sumL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix fockAct1 fockAct2 cPair)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory.KReal ReciprocityTheory.ChartRestriction.G.ThK.Real
namespace PositivityTheory.ThKG.CayleyTransformDarboux
structure Dic : Prop where
  laws : ActsLaws
  fock : FockEx
  range : PolRange
  fst : LieFirst
  snd : LieSecond
  line : LineEx
  frame : FrameEx
  even_im_hermitian_sub : Parity
def sumL {ι P : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module ℂ P] {r s : ℕ}
    (aP : ι → Mat r s →ₗ[ℂ] Module.End ℂ P) : (ι → Mat r s) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] _ : ι, P) :=
  ∑ w, (PiTensorProduct.mapMultilinear ℂ (fun _ : ι => P) (fun _ => P)).toLinearMap (fun _ => LinearMap.id) w ∘ₗ aP w ∘ₗ
    LinearMap.proj w
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def lamW (B : Base F E) (P Q R S : ℕ) (w : InfinitePlace F) : Ix R S → ℚ
  | .inl k => (if (k : ℕ) < P then ((B.mα w - B.mβ w : ℤ) : ℚ) / 2 - cPair R S else 0) + cPair P Q + (B.mβ w : ℚ) / 2
  | .inr l => (if (l : ℕ) < Q then ((B.mα w - B.mβ w : ℤ) : ℚ) / 2 + cPair R S else 0) - cPair P Q + (B.mβ w : ℚ) / 2
end PositivityTheory.ThKG.CayleyTransformDarboux
end


