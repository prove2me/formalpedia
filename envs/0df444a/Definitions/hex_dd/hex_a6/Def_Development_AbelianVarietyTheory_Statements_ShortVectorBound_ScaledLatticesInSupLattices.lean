-- Prove2me | Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
-- name    : Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T04:50:04.883517+00:00
-- url     : https://prove2.me/theorems/dda6263f-340d-51cf-9ca4-e89abe00b44d
-- title:
--   Scaled Lattices In Sup Lattices
-- statement:
--   Definitions and structural lemmas for Scaled Lattices In Sup Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ShortVectorBound/ScaledLatticesInSupLattices.lean

import Mathlib
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_64.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundOddRamifiedOfCharts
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
namespace GlobalTheory.PlaceTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie
def ramLoss (D : D7) {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) {j : ℕ} (w : WeightFamilies.Wt D j) : ℝ :=
  ∑ p ∈ D.host.condN.primeFactors, ((vLa la (p : K) : ℤ) : ℝ) * D.host.vdH p * (DF w : ℝ) / 2
def ThBoundSt : Prop :=
  ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (_hj : InR D j) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D),
    Oriented T EX → ∀ (w : WeightFamilies.Wt D j) (g : T.R j), g ∈ T.th j w →
    ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.PtA j la),
      ((-(ramLoss D la w + ((vLa la ((nnW (recB h.toLawsCore) hinj EX w : 𝓞 T.Q.c.F) : T.Q.c.F) : ℤ) : ℝ)) : ℝ) : EReal) ≤
        vAtV y g
def ShortBoundSt : Prop :=
  ∀ (D : D7) (T : Top D) (h : LawsP T) (_hs : LawsSh T) (j : ℕ) (_hj : InR D j) (hinj : Function.Injective D.what₂.OtoLL)
    (EX : ErrX D), Oriented T EX → ∀ (w : WeightFamilies.Wt D j) (g : T.R j), g ∈ T.sh j w →
    ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.PtA j la),
      ((-(ramLoss D la w + ((vLa la ((nnW (recB h.toLawsCore) hinj EX w : 𝓞 T.Q.c.F) : T.Q.c.F) : ℤ) : ℝ) +
          ((vLa la ((D.host.g 0 * D.host.g 1 : ℕ) : T.Q.c.F) : ℤ) : ℝ) * (D.R.f * D.R.r * w.n : ℕ) +
          ((vLa la (((T.dδ j w.n).pd : ℕ) : T.Q.c.F) : ℤ) : ℝ) * (DF w + D.R.f * D.R.r * w.n : ℕ)) : ℝ) : EReal) ≤ vAtV y g
def ScaledLatticesInSupLattices : Prop :=
  ∀ (D : D7) (T : Top D) (h : LawsP T) (_hs : LawsSh T) (j : ℕ) (hj : InR D j) (hinj : Function.Injective D.what₂.OtoLL)
    (EX : ErrX D), Oriented T EX → ∀ p : ℕ, (∀ n, (T.dδ j n).pd = p) →
    ∀ (ka wL wF : WeightFamilies.Wt D j) (T₀ nP : ℕ), IsF' ka wL wF T₀ nP →
      H2 (recPJ h j hj) (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF T₀) ka wL wF ∧
      ∀ n : GlobalTheory.RunIn.SecNorm (recB h.toLawsCore),
        H2 (GlobalTheory.RunIn.recPlusN h j hj n)
          (scalarsWithNorm n.N n.h0 n.h1 n.h2 n.h3 n.h4 (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF T₀)) ka wL wF
end GlobalTheory.PlaceTop


