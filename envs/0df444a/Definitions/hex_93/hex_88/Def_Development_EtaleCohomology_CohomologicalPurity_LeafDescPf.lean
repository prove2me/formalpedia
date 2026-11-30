-- Prove2me | Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:32:21.115585+00:00
-- url     : https://prove2.me/theorems/938832d0-8581-4a8a-948c-8fc67e23fc42
-- title:
--   Leaf Desc Pf
-- statement:
--   Definitions and structural lemmas for Leaf Desc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.Cl
abbrev resO (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (V : X.Opens) (n i : ℤ) :
    Hs q (opn U) n i →+ Hs q (opn (V.ι ⁻¹ᵁ U)) n i :=
  Hs.pull q (opnMap V.ι (V.ι ⁻¹ᵁ U) U le_rfl) n i
def LocVanO (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ) : Prop := ∀ (x : X) (W : X.Opens), x ∈ W →
  ∃ V : X.Opens, V ≤ W ∧ x ∈ V ∧ ∀ n < m, Subsingleton (Hs q (opn (V.ι ⁻¹ᵁ U)) n i)
def SepO (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ) : Prop := ∀ s : Hs q (opn U) m i,
  (∀ x : X, x ∉ U → ∃ V : X.Opens, x ∈ V ∧ resO q U V m i s = 0) → s = 0
def GlueO (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ) : Prop :=
  ∀ (A : Type) (V : A → X.Opens) (s : ∀ a, Hs q (opn ((V a).ι ⁻¹ᵁ U)) m i), (∀ x : X, x ∉ U → ∃ a, x ∈ V a) →
  (∀ a b, ∀ x ∈ V a, x ∈ V b → x ∉ U → ∃ (T : X.Opens) (ha : T ≤ V a) (hb : T ≤ V b)
    (ha' : T.ι ⁻¹ᵁ U ≤ X.homOfLE ha ⁻¹ᵁ ((V a).ι ⁻¹ᵁ U)) (hb' : T.ι ⁻¹ᵁ U ≤ X.homOfLE hb ⁻¹ᵁ ((V b).ι ⁻¹ᵁ U)),
    x ∈ T ∧ Hs.pull q (opnMap (X.homOfLE ha) _ _ ha') m i (s a) = Hs.pull q (opnMap (X.homOfLE hb) _ _ hb') m i (s b)) →
  ∃ c, ∀ a, resO q U (V a) m i c = s a
def LeafDescOSep : Prop := LeafDict → LeafFlq → ∀ (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ),
  LocVanO q U m i → SepO q U m i
def LeafDescOGlue : Prop := LeafDict → LeafFlq → ∀ (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ),
  LocVanO q U m i → GlueO q U m i
def LeafPcVan : Prop := ∀ (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ), LocVan q U m i → LocVanO q U m i
def LeafPcSep : Prop := ∀ (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ), SepO q U m i → Sep q U m i
def LeafPcGlue : Prop := ∀ (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ), GlueO q U m i → Glue q U m i
section
variable {q : ℕ} {X : Scheme.{0}} {U : X.Opens}
instance (p : Pc U) : IsOpenImmersion p.j := p.op
theorem pc_le (p : Pc U) : p.V ≤ p.j.isoOpensRange.hom ⁻¹ᵁ (p.j.opensRange.ι ⁻¹ᵁ U) := by
  rw [p.hV]
  intro y hy
  change (p.j.isoOpensRange.hom ≫ p.j.opensRange.ι) y ∈ U
  rw [Scheme.Hom.isoOpensRange_hom_ι]; exact hy
end
end LateralTheory.CohomologicalPurity.Cl


