-- Prove2me | Definitions.hex_aa.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaLin
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_EtaLin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T22:37:18.161996+00:00
-- url     : https://prove2.me/theorems/aa4319b6-0489-5cea-bac1-f854759b544e
-- title:
--   Eta Lin
-- statement:
--   Definitions and structural lemmas for Eta Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EtaLin.lean

import Definitions.hex_f8.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Rosati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {S : Scheme.{0}}
structure PreEta (b : Base D R) (N : ℕ) (s : S ⟶ Sp R) extends Pre b s where
  eta : D.La → (𝟙_ (Over S) ⟶ A)
  eta_add : ∀ x y, eta (x + y) = eta x * eta y
  eta_lin : ∀ (c : D.O) x, eta (c • x) = eta x ≫ act.act c
  eta_ker : ∀ x, eta (N • x) = 1
def PreEta.GeomAt {b : Base D R} {N : ℕ} {s : S ⟶ Sp R} (o : PreEta b N s) (k : Type) [Field k] (x : Sp k ⟶ S) : Prop :=
  ∃ I : TateIsoO D k (Over.mk x ⟶ o.A) (fun c g => g ≫ o.act.act c)
      (fun n g g' z => Out.WeilIs o.A (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left) n g g' (unitOn z)),
    ∀ y, toUnit _ ≫ o.eta y = I.ev N y
end GlobalTheory.UPel.HT


