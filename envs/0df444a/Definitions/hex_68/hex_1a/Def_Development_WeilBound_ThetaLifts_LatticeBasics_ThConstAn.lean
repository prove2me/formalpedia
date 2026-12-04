-- Prove2me | Definitions.hex_68.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstAn
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_ThConstAn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T14:59:45.387694+00:00
-- url     : https://prove2.me/theorems/681a5ef1-1f02-5ee4-804c-75f13bbe22b5
-- title:
--   Th Const An
-- statement:
--   Definitions and structural lemmas for Th Const An, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstAn.lean

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n' d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
local instance borelU {J : Matrix (Fin n) (Fin n) E} : BorelSpace (UA σ J) := ⟨rfl⟩
local instance topU {J : Matrix (Fin n) (Fin n) E} : IsTopologicalGroup (UA σ J) :=
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  Subgroup.instIsTopologicalGroupSubtypeMem _
def Ker (θ : UA σ X.J → UA σ W.J → ℂ) : Prop :=
  Continuous (fun x : UA σ X.J × UA σ W.J => θ x.1 x.2) ∧
    (∀ γ ∈ ratU σ X.J, ∀ γ' ∈ ratU σ W.J, ∀ g h, θ (γ * g) (γ' * h) = θ g h) ∧
    ∃ (C : ℝ) (k : ℕ), ∀ g h, ‖θ g h‖ ≤ C * ((ht g : ℝ) * ht h) ^ k
variable {θ : UA σ X.J → UA σ W.J → ℂ} {φ : UA σ W.J → ℂ} {μ : Measure (UA σ W.J)} {D : Set (UA σ W.J)}
end GlobalTheory.ThK.Dbl.TC
end


