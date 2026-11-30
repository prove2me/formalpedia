-- Prove2me | Definitions.hex_66.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SectionBaseChange
-- name    : Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SectionBaseChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:31:19.498077+00:00
-- url     : https://prove2.me/theorems/663e1aaa-f199-571b-a203-5f99db34dff8
-- title:
--   Section Base Change
-- statement:
--   Definitions and structural lemmas for Section Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/SectionBaseChange.lean

import Mathlib
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SectionBaseChangeTests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
def SecBC (Xo : Moduli Dw l) {c c' : Coeff l} (hle : c.F ≤ c'.F) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ f' ∈ sec Xo c' a n, ∃ (m : ℕ) (as : Fin m → c'.F) (fs : Fin m → Rul Xo c),
    (∀ i, fs i ∈ sec Xo c a n) ∧ IsBC hle f' as fs
def SecBCAll (Xo : Moduli Dw l) {c c' : Coeff l} (hle : c.F ≤ c'.F) : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), SecBC Xo hle a n
def IsBCTest {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {m : ℕ} (f' : Rul Xo c') (as : Fin m → c'.F)
    (fs : Fin m → Rul Xo c) : Prop :=
  ∀ (p' : TRing c'.F) [Algebra c.F p'.R] (h : AlgOver c c' hle p'.R) (y' : FrPt Xo c' p'.R)
    (p : TRing c.F) (φ : p.R →ₐ[c.F] p'.R) (y : FrPt Xo c p.R), FrMap φ y (y'.res hle h) →
    f' p' y' = ∑ i, algebraMap c'.F p'.R (as i) * φ (fs i p y)
def SecBCTest (Xo : Moduli Dw l) {c c' : Coeff l} (hle : c.F ≤ c'.F) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ f' ∈ sec Xo c' a n, ∃ (m : ℕ) (as : Fin m → c'.F) (fs : Fin m → Rul Xo c),
    (∀ i, fs i ∈ sec Xo c a n) ∧ IsBCTest hle f' as fs
end GlobalTheory.IndefiniteRowSideFullHecke.SectionBaseChangeTests


