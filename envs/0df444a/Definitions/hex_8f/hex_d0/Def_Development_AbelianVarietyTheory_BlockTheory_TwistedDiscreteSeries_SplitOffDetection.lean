-- Prove2me | Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:22:31.004332+00:00
-- url     : https://prove2.me/theorems/8fd04abd-40dc-5fc3-947b-694a3e386bf0
-- title:
--   Split Off Detection
-- statement:
--   Definitions and structural lemmas for Split Off Detection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitOffDetection.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.ThetaTrace
section Local
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (l) in

structure IsSplitOff (P : Ideal (𝓞 E)) (p : ℕ) : Prop where
  max : P.IsMaximal
  split : P ⊔ P.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤
  prime : p.Prime
  under : (p : 𝓞 E) ∈ P
  off : ¬ p ∣ l.M'
variable (Xo : Moduli Dw l) (c : Coeff l)
def HasTransform (P : Ideal (𝓞 E)) (p i : ℕ) (cq : c.F) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  HkEx (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (fun t y y' => FrBor t y y')
    (fun Ω _ _ _ y => hkKer (Xo := Xo) P p i Ω y) (fun Ω _ _ _ y C z => hkRelFr P p i (hkTr Xo c p) Ω y C z)
    (ex Dw a n) (hkScal c cq P i n)
def Detects (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  PtsDetect (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (fun t y y' => FrBor t y y') (ex Dw a n)
def FinKer (P : Ideal (𝓞 E)) (p i : ℕ) : Prop :=
  HkFin (K := c.F) (fun S _ _ => FrPt Xo c S) (fun Ω _ _ _ y => hkKer (Xo := Xo) P p i Ω y)
def IsTransform (P : Ideal (𝓞 E)) (p i : ℕ) (cq : c.F) (n : ℕ) (f g : Rul Xo c) : Prop :=
  HkRel (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z)
    (fun Ω _ _ _ y => hkKer (Xo := Xo) P p i Ω y) (fun Ω _ _ _ y C z => hkRelFr P p i (hkTr Xo c p) Ω y C z)
    (hkScal c cq P i n) f g
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
def cuspIn (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Submodule c.F (sec Xo c a n) :=
  (cusp Xo c U a n).comap (sec Xo c a n).subtype
def KeepsCusp (P : Ideal (𝓞 E)) (p i : ℕ) (cq : c.F) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ (hE : HasTransform Xo c P p i cq a n) (hD : Detects Xo c a n) (hF : FinKer Xo c P p i),
    HeckeStabW hE hD hF (cuspIn Xo c U a n)
variable {Xo c U} {P : Ideal (𝓞 E)} {p i : ℕ} {cq : c.F} {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ}
end Local
def SecTransform : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l)
    (c : Coeff l) (P : Ideal (𝓞 E)) (p i : ℕ) (cq : c.F) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ),
    1 ≤ Dw.p + Dw.q → IsSplitOff l P p → i ≤ Dw.p + Dw.q → Even n → HasTransform Xo c P p i cq a n
def CuspTransform : Prop :=
  ∀ (D : D7) (T : Core D), LawsM T → ∀ j, InR D j →
    ∀ (P : Ideal (𝓞 D.host.E)) (p i : ℕ) (cq : T.Q.c.F) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ),
      IsSplitOff T.Q.l P p → i ≤ D.R.r → Dom a n → KeepsCusp (T.Q.Xo j) T.Q.c (T.U j) P p i cq a n
def HeckeTransform : Prop := SecTransform ∧ CuspTransform
end GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection


