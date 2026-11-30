-- Prove2me | Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ShortAtLevelPrime
-- name    : Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ShortAtLevelPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:00:50.389171+00:00
-- url     : https://prove2.me/theorems/66c59b93-32bd-5c46-ac70-25a4b8bdda31
-- title:
--   Short At Level Prime
-- statement:
--   Definitions and structural lemmas for Short At Level Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GoodPlaces/ShortAtLevelPrime.lean

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}
def degPlus {j : ℕ} (w : WeightFamilies.Wt D j) : ℕ := ∑ t, ∑ k, w.aP t k
def degMinus {j : ℕ} (w : WeightFamilies.Wt D j) : ℕ := ∑ t, ∑ k, w.aM t k
def degTot {j : ℕ} (w : WeightFamilies.Wt D j) : ℕ := degPlus w + degMinus w
def frn {j : ℕ} (w : WeightFamilies.Wt D j) : ℕ := D.R.f * D.R.r * w.n
def v_vw {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (x : K) : ℝ := ((vLa la x : ℤ) : ℝ)
def Oriented (T : Full D) (i : Fin 2) (π : 𝓞 D.host.E) : Prop :=
  π * T.Q.H.bar π = (D.host.g i : 𝓞 D.host.E) ∧ T.Q.l.Mb ≤ Ideal.span {T.Q.H.bar π}
def ShortAtLevelPrime : Prop :=
  ∀ (D : D7) (T : Full D), LawsFull T → ∀ (j : ℕ), InR D j → ∀ (w : WeightFamilies.Wt D j) (g : T.R j), g ∈ T.toTop.sh j w →
    ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.toTop.PtA j la) (i : Fin 2) (π : 𝓞 D.host.E) (τ : D.host.E →+* ℂ),
      ((D.host.g i : ℕ) : 𝓞 T.Q.c.F) ∈ la.asIdeal → Oriented T i π → InPsi T.Q.H τ →
      ((-((degPlus w : ℝ) * v_vw la (embK T.Q.c τ π) + (degMinus w : ℝ) * v_vw la (embK T.Q.c τ (T.Q.H.bar π)) +
          (frn w : ℝ) * v_vw la ((D.host.g 0 * D.host.g 1 : ℕ) : T.Q.c.F)) : ℝ) : EReal) ≤ vAtV y g
def ShortAtOwnPrime : Prop :=
  ∀ (D : D7) (T : Full D), LawsFull T → ∀ (j : ℕ), InR D j → ∀ (w : WeightFamilies.Wt D j) (g : T.R j), g ∈ T.toTop.sh j w →
    Nat.Coprime (T.dδ j w.n).pd (D.host.QS * D.host.q * D.host.d) →
    ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.toTop.PtA j la),
      (((T.dδ j w.n).pd : ℕ) : 𝓞 T.Q.c.F) ∈ la.asIdeal →
      ((-(v_vw la (((T.dδ j w.n).pd : ℕ) : T.Q.c.F) * ((degTot w : ℝ) + 2 * (frn w : ℝ))) : ℝ) : EReal) ≤ vAtV y g
def ShortAssembly : Prop :=
  ∀ (D : D7) (T : Full D) (h : LawsFull T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (s : 𝓞 T.Q.c.F), s ≠ 0 →
    (∀ g : T.R j, g ∈ T.toTop.sh j w → ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.toTop.PtA j la),
      0 ≤ ((v_vw la ((s : T.Q.c.F) * ((D.host.g 0 * D.host.g 1 : ℕ) : T.Q.c.F) ^ frn w) : ℝ) : EReal) + vAtV y g) →
    (recPJ h.p j hj).Thc s w ≤ (recB h.p.toLawsCore).Mlat j w
def ShortLevelOwnAssembly : Prop := ShortAtLevelPrime ∧ ShortAtOwnPrime ∧ ShortAssembly
end GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime


