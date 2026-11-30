-- Prove2me | Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
-- name    : Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:47:35.131053+00:00
-- url     : https://prove2.me/theorems/9b0b2973-29f3-4e3e-a274-0d1bdec54214
-- title:
--   Not Good Of No Data
-- statement:
--   Definitions and structural lemmas for Not Good Of No Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/NotGoodOfNoData.lean

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.Gal Formalism.ConjugateSelfDual
namespace GlobalTheory.TwistGoodCounterexample
variable {D : D7}
def PartCUp (i : D.ntw.Tw) (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ) (e : ℝ) : Prop :=
  ∀ lam : D.ntw.abelian₂ i, BlochKatoReduction.Gen.thEval D.ntw i Q lam k' (BlochKatoReduction.Gen.psiAt (D.ntw.sideL i lam) ψ') ≠ 0 ∧
    BlochKatoReduction.Gen.vK (D.ntw.Ok i k') (D.ntw.l i) (BlochKatoReduction.Gen.thEval D.ntw i Q lam k' (BlochKatoReduction.Gen.psiAt (D.ntw.sideL i lam) ψ')) ≤
      BlochKatoReduction.Gen.c0 D.ntw i lam + e
def GoodUp (I : TwIn D) (i : D.ntw.Tw) (b : Bool) (Q : Finset (PlE D.host)) (k' : ℕ)
    (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ) : Prop :=
  ∃ n : ℕ, TwGoodOne D ⟨I.E, fun _ => n, I.S⟩ i b Q k' ψ
def patch (p : D.what₂.places.Pl → NChoice D) : NChoice D where
  twI w := (p w).twI w
  twI_l w := (p w).twI_l w
  sd w := (p w).sd w
  Q w := (p w).Q w
  k' w := (p w).k' w
  psi' w := (p w).psi' w
  Oe w := (p w).Oe w
  crOe w := (p w).crOe w
  domOe w := (p w).domOe w
  dvrOe w := (p w).dvrOe w
  algOe w := (p w).algOe w
  algOOe w := (p w).algOOe w
  towOe w := (p w).towOe w
  Oe_inj w := (p w).Oe_inj w
  Oe_fin w := (p w).Oe_fin w
  Oe_loc w := (p w).Oe_loc w
  embW w := (p w).embW w
  embW_w w := (p w).embW_w w
  eMt w := (p w).eMt w
  eMt_basis w := (p w).eMt_basis w
  eMt_lat w := (p w).eMt_lat w
end GlobalTheory.TwistGoodCounterexample
end


