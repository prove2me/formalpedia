-- Prove2me | Definitions.hex_dd.hex_c6.Def_Development_WeilBound_ThetaLifts_TowerModels_Hypotheses2
-- name    : Development_WeilBound_ThetaLifts_TowerModels_Hypotheses2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:16:40.248951+00:00
-- url     : https://prove2.me/theorems/ddc69d8b-fbc1-5a38-8a41-406264813cab
-- title:
--   Hypotheses2
-- statement:
--   Definitions and structural lemmas for Hypotheses2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/Hypotheses2.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
def WeilPairExists : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ ψ : AddChar (AF F) ℂ, Continuous ψ → (∀ x : F, ψ (algebraMap F (AF F) x) = 1) → ψ ≠ 1 →
    ∀ (n d : ℕ) (JX : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) E),
      (∀ i j, σ (JX j i) = JX i j) → JX.det ≠ 0 → (∀ i j, σ (JW j i) = -JW i j) → JW.det ≠ 0 →
      ∀ co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JW)) (Fin n × Fin d),
        (∀ x : Matrix (Fin n) (Fin d) E, ∃ y z : Fin n × Fin d → F,
          co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
        ∀ χX χW : Chr F E, IsHecke F E χX → IsHecke F E χW →
          ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χX n →
          ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χW d →
          ∃ om, IsUWeilPair (cA σ) (adeleClass F) ψ (-1) (incM F JX) (incM F JW) co χX χW om
end PositivityTheory.ThKG.Tow
end


