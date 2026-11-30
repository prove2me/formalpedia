-- Prove2me | Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:34:54.987048+00:00
-- url     : https://prove2.me/theorems/8584482c-cd80-59ad-80be-374272d17d53
-- title:
--   Unramified Character
-- statement:
--   Definitions and structural lemmas for Unramified Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnramifiedCharacter.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def compFin (D : D7) (w : HeightOneSpectrum (𝓞 D.host.F)) :
    Af D.host.F ⊗[D.host.F] D.host.E →+* Fv D.host.F w ⊗[D.host.F] D.host.E :=
  (Algebra.TensorProduct.map (evalV D.host.F w) (AlgHom.id D.host.F D.host.E)).toRingHom
def ExtUnramAt (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∀ (P : Ideal (𝓞 D.host.E)) [P.IsPrime], P.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 D.host.F) P
def CharUnramAt (D : D7) (χ : (AE D)ˣ →* Circle) (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → (∀ w, w ≠ v → compFin D w (finPart D (x : AE D)) = 1) →
    finPart D (x : AE D) ∈ intAE D → finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D → χ x = 1
def InStabAt (V : HSp D) (L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (v : HeightOneSpectrum (𝓞 D.host.F))
    (k : GA D V) : Prop :=
  (Formalism.L2.Theta.mt V k).map (infPart D) = 1 ∧
    (∀ w, w ≠ v → ((Formalism.L2.Theta.mt V k).map (finPart D)).map (compFin D w) = 1) ∧
    ∀ y, y ∈ latHat D.host.F D.host.E (L : Set (Fin V.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt V k).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (L : Set (Fin V.rank → D.host.E))
def VacFixedAt (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    CharUnramAt D χS v → CharUnramAt D χT v →
    ∀ (LS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (LT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)),
      IsSelfDualC S LS → IsSelfDualC T LT →
      ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f →
        IsLatVac (heisO ψ S T) (latO S T (LS : Set _) (LT : Set _) fun w => w = v) f →
        ∀ (k : GA D S) (k' : GA D T), InStabAt S LS v k → InStabAt T LT v k' → om (k, k') f = f
def VacFixed (D : D7) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 D.host.F), ExtUnramAt D v → VacFixedAt D v
end GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
end


