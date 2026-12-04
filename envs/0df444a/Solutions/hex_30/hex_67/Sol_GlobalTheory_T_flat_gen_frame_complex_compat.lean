-- Prove2me | solution 1 for GlobalTheory.T.flat_gen_frame_complex_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:23:38.741025+00:00
-- url     : https://prove2.me/submissions/bef11d27-93d8-48af-b8fc-806192b9e62d

import Mathlib
import Definitions.hex_09.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompat
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_fc.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompatStatement
import Theorems.hex_ee.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_flatGen_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (φ φ₀ : FrameFn Xo c) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n), IsTypeFn H D.p D.q ty → IsFlatGen U τ φ FU i → IsFlatGen U τ φ₀ FU i → (∀ y : Sp ℂ ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap (algebraMap c.F ℂ) → Set.range y ⊆ U → ∃ P, IsPeriod (FU.Di i) ty P ∧ under y = FU.u i P) → ∃ a : c.F, a ≠ 0 ∧ ∀ (F : Type) [Field F] (β : c.F →+* F) y v w, IsFramed U τ β y v w → φ F y v w = β a * φ₀ F y v w := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.flatGen_unique | exact GlobalTheory.CompanionTheory.Ar.Flat.flatGen_unique | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.flatGen_unique <;> assumption)
end _root_.GlobalTheory.T
