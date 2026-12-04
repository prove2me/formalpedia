-- Prove2me | Definitions.hex_3d.hex_b3.Def_Development_WeilBound_ThetaLifts_WeilDomination_MatchEx
-- name    : Development_WeilBound_ThetaLifts_WeilDomination_MatchEx
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:13:55.107685+00:00
-- url     : https://prove2.me/theorems/3db39939-7b4d-5765-9269-1c3fe6906fb0
-- title:
--   Match Ex
-- statement:
--   Definitions and structural lemmas for Match Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/MatchEx.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_IsLocallyConstantFinprodEvalV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKClose.Partner
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d}
def Fam (M : Model σ X Y) (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) : Prop :=
  (∀ v, φ v ∈ SB (Fin n × Fin d → Fv F v)) ∧ ∀ᶠ v in cofinite, φ v = M.vac v
def finPartFn (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) (y : Fin n × Fin d → Af F) : ℂ :=
  ∏ᶠ v, φ v fun i => evalV F v (y i)
end Pair
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
end PositivityTheory.ThKClose.Partner
namespace PositivityTheory.ThKClose
end PositivityTheory.ThKClose
end


