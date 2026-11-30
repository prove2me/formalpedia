-- Prove2me | Definitions.hex_9f.hex_75.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe
-- name    : Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:47:05.140064+00:00
-- url     : https://prove2.me/theorems/9f75a694-3c16-55d0-a6e7-825ef71e0837
-- title:
--   Exists Etale Mono Mu Twist Into Torsor Sheaf Of Mu Quotient And Preshe
-- statement:
--   Definitions and structural lemmas for Exists Etale Mono Mu Twist Into Torsor Sheaf Of Mu Quotient And Preshe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe.lean

import Definitions.hex_97.hex_90.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotien
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
def MuTwistQuotientEmbedsInUnitTorsorPresheaf : Prop :=
  ∀ (q : ℕ) [NeZero q] (T : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))) (τ : twF q 1 ⟶ T),
    (∀ (A : CommRingCat.{0}) (l : List (Prim q A)), (l.map fun ζ => ζ.1).prod = 1 →
      (l.map fun ζ => (τ.app A).hom (twGenR A ζ)).sum = 0) →
    ∃ (G : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))) (ι : T ⟶ G),
      (∀ A, Function.Injective (ι.app A).hom) ∧
      ∃ s : ∀ A : CommRingCat.{0}, Aˣ → G.obj A,
        (∀ (A B : CommRingCat.{0}) (f : A ⟶ B) (v : Aˣ), (G.map f).hom (s A v) = s B (Units.map f.hom.toMonoidHom v)) ∧
        ∀ (A : CommRingCat.{0}) (ζ : Prim q A) (v w : Aˣ), (w : A) = ζ.1 * v →
          s A w = s A v + (ι.app A).hom ((τ.app A).hom (twGenR A ζ))
end LateralTheory.EtaleFoundations


