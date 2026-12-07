-- Prove2me | Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:19.504422+00:00
-- url     : https://prove2.me/theorems/d25c2043-7d13-59fa-8c8f-509048e43c31
-- title:
--   Mem Pol Data
-- statement:
--   Definitions and structural lemmas for Mem Pol Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/MemPolData.lean

import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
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
namespace PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {Y : Spc F E n} {W : Spc F E d} {Y₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
  {M : Model σ Y W} {om : Rep σ Y W} {M₁ : Model σ Y₁ W₁} {om₁ : Rep σ Y₁ W₁} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)} {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {Ev : Fn F n d → Fn F n₁ d₁}
  {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}
section Pt
variable {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] {Q₁ : Pl F → Type} [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)]
  {pi₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁} {p₁ : ∀ v, Fl F v n₁ d₁ →ₗ[ℂ] Q₁ v}
end Pt
end PositivityTheory.ThKG.Loc
end


