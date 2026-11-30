-- Prove2me | Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:20:28.714187+00:00
-- url     : https://prove2.me/theorems/a7e1c0a3-ee8a-587d-9b94-f59edff8bd7b
-- title:
--   Split Sum Stab Lattice
-- statement:
--   Definitions and structural lemmas for Split Sum Stab Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitSumStabLattice.lean

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def IsSplitSum (e : AE D) : Prop :=
  IsSplitIdem D e ∨ ∃ P : Finset (Formalism.L2.DIV.Pl D.host.E), IsIdemSum e P
def StabLat (V : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (g : GA D V) : Prop :=
  ∀ y : Fin V.rank → Formalism.IndefR.Lev.EAf D,
    y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ ↔
      (Formalism.IndefR.Lev.finE V g).val.mulVec y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ
def pullPt (S T : HSp D) (g : GA D S) (h : GA D T) (t : WO S T) : WO S T :=
  HMul.hMul (HMul.hMul (mt T h⁻¹) (t : Matrix (Fin T.rank) (Fin S.rank) (AE D))) (mt S g)
def LinearLaw (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
    (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    (e a : AE D) (Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)) : Prop :=
  ∀ (g : GA D S) (h : GA D T), SuppAt e S g → SuppAt e T h → StabLat S ΛS g → StabLat T ΛT h →
    ∀ x y : (AE D)ˣ, IsDetAt e S g x → IsDetAt e T h y →
      ∀ Φ : WO S T → ℂ, IsSBHalf a (latO S T ΛS ΛT fun _ => True) Φ →
        om (g, h) (Tm Φ) = (((χT x : ℂ))⁻¹ * (χS y : ℂ)) • Tm (fun t => Φ (pullPt S T g h t))
def WeilSplitFormula (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
      (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)),
      IsSelfDualC S ΛS → IsSelfDualC T ΛT →
      ∀ f₀ : WO S T → ℂ, IsVacO ψ θ S T sS sT ΛS ΛT f₀ →
      ∀ e : AE D, IsSplitSum e →
        (∀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm →
          LinearLaw S T χS χT om ΛS ΛT e e Tm) ∧
        (∀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) (cA D e) (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm →
          LinearLaw S T χS χT om ΛS ΛT e (cA D e) Tm)
def WeilSplitFormulaAll : Prop := ∀ D : D7, WeilSplitFormula D
end GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice
end


