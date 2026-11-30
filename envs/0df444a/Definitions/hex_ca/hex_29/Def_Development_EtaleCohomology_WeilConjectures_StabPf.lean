-- Prove2me | Definitions.hex_ca.hex_29.Def_Development_EtaleCohomology_WeilConjectures_StabPf
-- name    : Development_EtaleCohomology_WeilConjectures_StabPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:25.5728+00:00
-- url     : https://prove2.me/theorems/ca2994d7-b43b-4289-ad6c-554047348200
-- title:
--   Stab Pf
-- statement:
--   Definitions and structural lemmas for Stab Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/StabPf.lean

import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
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
namespace LateralTheory.EWeil.StabPf
section Proj
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) {X : Scheme.{0}} (p : X ⟶ Sp K)
def proj : geom Ω p ⟶ geom L p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω))) (by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, pullback.condition]
    congr 3)
end Proj
def Desc : Prop := Base → ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K], (l : K) ≠ 0 →
  ∀ {X : Scheme.{0}} (p : X ⟶ Sp K), IsProper p → ∀ (n : ℤ) (k : ℕ)
    (y : HtL l k (sch.obj (geom (AlgebraicClosure K) p)) n 0),
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L)
      (z : HtL l k (sch.obj (geom L p)) n 0), pull _ (sch.map (proj L p)) _ n z = y
end LateralTheory.EWeil.StabPf


