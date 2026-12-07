-- Prove2me | Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
-- name    : Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:21.172418+00:00
-- url     : https://prove2.me/theorems/497b8264-e1c5-5ed8-af18-3b8c69f65b3e
-- title:
--   Rinf Zero
-- statement:
--   Definitions and structural lemmas for Rinf Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RinfZero.lean

import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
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
namespace PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
def RInf (B : Base F E) (om : Rep σ X W) : Lines σ W ⊕ KInf σ W B.emb → SInf F (Fin n × Fin d) → SInf F (Fin n × Fin d) → Prop
  | .inl γ, f, g => ActsD (evI F) (fun t => om (1, γ.1 (Multiplicative.ofAdd t))) f g
  | .inr k, f, g => Acts (evI F) (om (1, k.1)) f g
end Pair
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
end PositivityTheory.ThKF
end


