-- Prove2me | Definitions.hex_e8.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_StageLift
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_StageLift
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:57:55.03133+00:00
-- url     : https://prove2.me/theorems/e8ac50c8-39ff-52e3-be16-dd7ea2385e97
-- title:
--   Stage Lift
-- statement:
--   Definitions and structural lemmas for Stage Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/StageLift.lean

import Definitions.hex_59.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_ExtremeSph
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel
namespace PositivityTheory.Rg.BcB.N3.Pse
open PositivityTheory.Rg.BcB.N3
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def KInj {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GL (Fin n) k) V} {σ : Representation ℂ (GL (Fin n) k) W} (T : π.IntertwiningMap σ) : Prop :=
  ∀ v ∈ fixed π (KO k (Fin n)), T v = 0 → v = 0
def GL2SphericalSwap : Prop := ∀ a b : ℂˣ, ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖ →
  ∃ T : (iP (k := k) ![a, b]).IntertwiningMap (iP (k := k) ![b, a]), KInj k T
def StageLift : Prop := ∀ (n : ℕ) (η : Fin n → ℂˣ) (i j : Fin n), j.val = i.val + 1 →
  (∃ T : (iP (k := k) ![η i, η j]).IntertwiningMap (iP (k := k) ![η j, η i]), KInj k T) →
  ∃ T : (iP (k := k) η).IntertwiningMap (iP (k := k) (η ∘ Equiv.swap i j)), KInj k T
def ExpSph : Prop := ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
  IsSmooth π → π.IsIrreducible → IsSpherical π → ∃ (η : Fin n → ℂˣ) (f : π.IntertwiningMap (iP (k := k) η)), f ≠ 0
def SatPerm : Prop := ∀ (n : ℕ) (ξ η : Fin n → ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → π.IsIrreducible → IsSpherical π → IsSubquotient π (iP (k := k) ξ) →
  (∃ f : π.IntertwiningMap (iP (k := k) η), f ≠ 0) → ∃ σ : Equiv.Perm (Fin n), η = ξ ∘ σ
def Bubble : Prop := StageLift k → GL2SphericalSwap k → ∀ (n : ℕ) (ξ : Fin n → ℂˣ), Mono ξ → ∀ (σ : Equiv.Perm (Fin n)) (V : Type)
  [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), π.IsIrreducible → IsSpherical π →
  (∃ f : π.IntertwiningMap (iP (k := k) (ξ ∘ σ)), Function.Injective f) →
  ∃ f : π.IntertwiningMap (iP (k := k) ξ), Function.Injective f
end PositivityTheory.Rg.BcB.N3.Pse
end


