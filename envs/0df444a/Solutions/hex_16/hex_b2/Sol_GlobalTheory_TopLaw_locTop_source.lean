-- Prove2me | solution 1 for GlobalTheory.TopLaw.locTop_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:03:23.607495+00:00
-- url     : https://prove2.me/submissions/35081ea7-bf96-4621-a2ab-277afc9933ae

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_b3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopInvariant
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_ab.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopSource
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetGen
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Theorems.hex_77.hex_86.Thm_GlobalTheory_TopLaw_ftY_comp_glint
import Theorems.hex_34.hex_50.Thm_GlobalTheory_TopSrc_phiTop_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.TopLaw
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hL : L.Ok Ch sel mu cst G m2) {b : L.β (m2 + 1)} {P : rowSG Pr sel mu}
    {k : GLint X.E (R.N (m2 + 1)) P.1} {a : X.Kˣ} (hk : LevAt (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b) P k a)
    (y : HomE X.E (R.N (m2 + 1)) (R.N R.m)) {y' y'' : Sp X.E (R.N (m2 + 1))}
    (hG : P.1 ∈ Pr.vGs → ∀ i, IntAt P.1 ((qOf P.1 : X.E) * y' i))
    (hQ : P.1 ∉ Pr.vGs → ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * y' i))
    (hG' : P.1 ∈ Pr.vGs → k.1 y'' - y' ∈ stdAt X.E _ P.1)
    (hQ' : P.1 ∉ Pr.vGs → ((qOf P.1 : X.E) ^ cst.M)⁻¹ • (k.1 y'' - y') ∈ stdAt X.E _ P.1) :
    locTop Ch sel mu cst m2 P (y ∘ₗ k.1.toLinearMap) y'' * rhoS Ch sel mu (m2 + 1) P ((LinearEquiv.det k.1 : X.Eˣ) : X.E) =
      (a : X.K) * locTop Ch sel mu cst m2 P y y' := by
  have h1 := GlobalTheory.TopLaw.ftY_comp_glint sel mu cst hL.cst_ok P (hL.depthQ P) k (atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ y) y' y'' hG hQ hG' hQ'
  have h2 := GlobalTheory.TopSrc.phiTop_level Ch sel mu cst L G m2 hX hPr hL b P k a hk.1 hk.2 (prXp X.E R ∘ₗ y)
  unfold locTop
  rw [mul_right_comm, ← mul_assoc]
  exact congrArg₂ (· * ·) h2 h1
end GlobalTheory.TopLaw
