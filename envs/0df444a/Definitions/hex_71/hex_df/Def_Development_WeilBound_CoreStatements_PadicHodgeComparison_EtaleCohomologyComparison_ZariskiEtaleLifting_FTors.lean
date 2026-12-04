-- Prove2me | Definitions.hex_71.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:50:14.446515+00:00
-- url     : https://prove2.me/theorems/71df437c-507e-54c6-8307-44c61bbea9b6
-- title:
--   FTors
-- statement:
--   Definitions and structural lemmas for FTors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FTors.lean

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
import Definitions.hex_70.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FKstep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
namespace CrystallineSemistableComparison.B
def torsRLe {R : Type} [CommRing R] {M : Type w'} [AddCommGroup M] [Module R M] (K : Cx.{w} R) (s : R) (n : ℕ)
    (ε : M →ₗ[R] K.X 0) : Prop :=
  (∀ x, K.d 0 (ε x) = 0) ∧ InjUpTo s ε ∧ ExactUpTo s ε (K.d 0) ∧ ∀ i ≤ n, ExactUpTo s (K.d i) (K.d (i + 1))
end CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
def torsPi (e : ℕ) : Gam (e + 1) →* Gam e where
  toFun a := Multiplicative.ofAdd fun k => Multiplicative.toAdd a k.castSucc
  map_one' := rfl
  map_mul' _ _ := rfl
def torsLast (e : ℕ) : Gam (e + 1) →* Multiplicative ℕ where
  toFun a := Multiplicative.ofAdd (Multiplicative.toAdd a (Fin.last e))
  map_one' := rfl
  map_mul' _ _ := rfl
section Tower
variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {j : C' ⥤ C} {U : UF C}
abbrev torsGp (L : Line j U) (S : C) (m : ℕ) : End (L.Ξ.obj S) := End.of (L.γ.app S) ^ m
def torsStep (L : Line j U) {e : ℕ} {S : C} (g : Gam e →* End S) : Gam (e + 1) →* End (L.Ξ.obj S) :=
  (MonoidHom.noncommCoprod ((L.Ξ.mapEnd S).comp (g.comp (torsPi e))) ((powersHom (End (L.Ξ.obj S)) (End.of (L.γ.app S))).comp (torsLast e))
    (fun a b => by
      refine Commute.pow_right ?_ _
      show L.γ.app S ≫ L.Ξ.map (g (torsPi e a)) = L.Ξ.map (g (torsPi e a)) ≫ L.γ.app S
      exact (L.γ.naturality _).symm)).comp ((MonoidHom.id _).prod (MonoidHom.id _))
end Tower
end CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
end CrystallineSemistableComparison.B


