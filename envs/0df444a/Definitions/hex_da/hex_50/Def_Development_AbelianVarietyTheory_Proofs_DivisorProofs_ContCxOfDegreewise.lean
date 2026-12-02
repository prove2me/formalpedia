-- Prove2me | Definitions.hex_da.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContCxOfDegreewise
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContCxOfDegreewise
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T10:23:41.373428+00:00
-- url     : https://prove2.me/theorems/da50487b-cc22-5b36-969a-ca063612c017
-- title:
--   Cont Cx Of Degreewise
-- statement:
--   Definitions and structural lemmas for Cont Cx Of Degreewise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContCxOfDegreewise.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CochainLim
universe v u w w'
variable {C : Type u} [Category.{v} C] [Preadditive C]
def pb {A B L : CochainComplex C ℤ} {n : ℤ} (f : A ⟶ B) (z : Cochain B L n) : Cochain A L n :=
  (Cochain.ofHom f).comp z (zero_add n)
section Rel
variable {I : Type w} [Category.{w'} I] [IsCofiltered I] {K : I ⥤ CochainComplex C ℤ} (c : Cone K)
  (L : CochainComplex C ℤ)
def Q (n m a : ℤ) : Prop :=
  ∀ (i : I) (w : Cochain (K.obj i) L m) (z : Cochain c.pt L n), δ m (m + 1) w = 0 →
    δ n m z = pb (c.π.app i) w → (∀ p q (h : p + m = q), a < p → w.v p q h = 0) →
    (∀ p q (h : p + n = q), a < p → z.v p q h = 0) →
    ∃ (k : I) (f : k ⟶ i) (b : Cochain (K.obj k) L n) (y : Cochain c.pt L (n - 1)),
      δ n m b = pb (K.map f) w ∧ pb (c.π.app k) b = z + δ (n - 1) n y
end Rel
section Step
variable {I : Type w} [Category.{w'} I] [IsCofiltered I] {K : I ⥤ CochainComplex C ℤ} (c : Cone K)
  (L : CochainComplex C ℤ)
end Step
section Main
variable {I : Type w} [Category.{w'} I] [IsCofiltered I] {K : I ⥤ CochainComplex C ℤ} (c : Cone K)
  (L : CochainComplex C ℤ)
end Main
end GlobalTheory.CochainLim
end


