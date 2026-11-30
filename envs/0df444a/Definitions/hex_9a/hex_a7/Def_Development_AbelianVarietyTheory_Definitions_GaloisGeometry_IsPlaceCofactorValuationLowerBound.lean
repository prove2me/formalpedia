-- Prove2me | Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:07:53.353062+00:00
-- url     : https://prove2.me/theorems/9aa7f4ee-59a0-4d99-94b1-a7878542f852
-- title:
--   Is Place Cofactor Valuation Lower Bound
-- statement:
--   Definitions and structural lemmas for Is Place Cofactor Valuation Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsPlaceCofactorValuationLowerBound.lean

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwU
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
def SiteAdm (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (Fl : Fills (D.gat u w hg)) (Lv : Levels Fl) (Ch : Chain Lv) : Prop :=
  ∃ (_ : Fact (D.what₂.places.resChar w).Prime) (std : _) (vp : _) (unif : _) (eO : _) (eO_spec : _) (dG : ℕ → ℕ)
    (dG_spec : _) (om : _) (Y5 : FormalGroupSystem.Pend (FormalGroupSystem.Sys.mk (D.gat u w hg) Fl Lv Ch std vp unif eO eO_spec dG dG_spec om)),
    FormalGroupSystem.admitted D _ Y5 ∧ dG 0 = 0 ∧ ∀ j, dG j ≤ padicValNat (D.what₂.places.resChar w) (D.mem u).C.DGam
def phAt {p : ℕ} [Fact p.Prime] (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p)) (j : ℕ) (v : X.Pl) :
    MvPowerSeries (X.EA j ⊕ X.EA j) (K0 p) :=
  ∑ e : Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)),
    sub2 p be (MvPowerSeries.X (Sum.inl ⟨v, e⟩)) (MvPowerSeries.X (Sum.inr ⟨v, e⟩))
def IsPlaceCofactorValuationLowerBound {p : ℕ} [Fact p.Prime] (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p)) (j : ℕ) (v : X.Pl) (g : ℝ) : Prop :=
  ∀ U : MvPowerSeries (X.EA j ⊕ X.EA j) (K0 p), IntS p (inParam p U) →
    ∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ), ∃ a : WW p,
      MvPolynomial.coeff n (applyD (X.PIv j I v) (X.ThZA (K0 p) j (expS p (-phAt X be j v) * U))) =
        (p : K0 p) ^ ⌈g⌉ * algebraMap (WW p) (K0 p) a
def inE {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ) (v : X.Pl) :
    Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) ⊕ Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) →
      X.EA j ⊕ X.EA j :=
  Sum.map (fun e => (⟨v, e⟩ : X.EA j)) (fun e => (⟨v, e⟩ : X.EA j))
def thOne {p : ℕ} [Fact p.Prime] {n' r0 r1 : ℕ} (B : OmBasis p n') (be : MvPowerSeries (Fin 2) (K0 p))
    (U : MvPowerSeries (Eidx n' r0 r1 ⊕ Eidx n' r0 r1) (K0 p)) : MvPowerSeries (Zidx n' r0 r1) (K0 p) :=
  ThZ B (K0 p) 1 (expS p (-(∑ e : Eidx n' r0 r1, sub2 p be (MvPowerSeries.X (Sum.inl e)) (MvPowerSeries.X (Sum.inr e)))) * U)
def toFin {n : ℕ} [NeZero n] (s : ZMod n) : Fin n := ⟨s.val, ZMod.val_lt s⟩
def inLetters {n r0 r1 : ℕ} [NeZero n] {R : Type} [Semiring R] (f : MvPowerSeries (Zidx n r0 r1) R) :
    MvPowerSeries (ZMod n × Fin r0 × Fin r1) R :=
  resV (fun x => (toFin x.1, x.2)) f
end GlobalTheory.TwU
end


