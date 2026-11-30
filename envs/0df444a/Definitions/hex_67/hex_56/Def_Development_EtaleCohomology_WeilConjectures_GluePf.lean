-- Prove2me | Definitions.hex_67.hex_56.Def_Development_EtaleCohomology_WeilConjectures_GluePf
-- name    : Development_EtaleCohomology_WeilConjectures_GluePf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:31:25.922855+00:00
-- url     : https://prove2.me/theorems/675669b4-370f-5855-81d5-80c41cb18cca
-- title:
--   Glue Pf
-- statement:
--   Definitions and structural lemmas for Glue Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/GluePf.lean

import Definitions.hex_b5.hex_44.Def_Development_EtaleCohomology_WeilConjectures_LocalVanCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
namespace LateralTheory.EWeil.Gys.LV.GluePf
open LateralTheory.EWeil LateralTheory.EWeil.Gys LateralTheory.EWeil.Gys.LV
def Sig : Prop := ∀ (l r : ℕ) (P : SPair l r) {T : Type} (Q : T → SPair l r) (g : ∀ t, (Q t).Hom P),
  ∃ (P' : SPair l r) (f : P'.Hom P) (a : ∀ t, (Q t).Hom P'), (∀ t, (a t).fX ≫ f.fX = (g t).fX) ∧
    Nonempty (IsColimit (Cofan.mk P'.X fun t => (a t).fX)) ∧ Nonempty (IsColimit (Cofan.mk P'.U fun t => (a t).fU)) ∧
    ((∀ x : P.X, ∃ t, x ∈ Set.range (g t).fX) → Surjective f.fX)
def ShvSigma : Prop := ∀ (R : Type) [CommRing R] (F : GlobalTheory.EtC.Shv R) {T : Type} {Y : T → Scheme.{0}} (c : Cofan Y), IsColimit c →
  Function.Bijective (fun (s : GlobalTheory.EtC.Sec F c.pt) (t : T) => GlobalTheory.EtC.Sec.res (c.inj t) s)
end LateralTheory.EWeil.Gys.LV.GluePf


