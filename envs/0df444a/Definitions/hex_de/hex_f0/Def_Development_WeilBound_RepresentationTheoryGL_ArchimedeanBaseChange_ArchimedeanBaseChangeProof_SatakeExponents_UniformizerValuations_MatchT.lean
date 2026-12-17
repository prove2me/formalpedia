-- Prove2me | Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:20.219678+00:00
-- url     : https://prove2.me/theorems/def0247b-2dbc-5499-86bd-b413d34999ef
-- title:
--   Match T
-- statement:
--   Definitions and structural lemmas for Match T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/MatchT.lean

import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
namespace PositivityTheory.Rg.BcB.F.MT
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (ordL)
def lone2 (a b : ℕ) (w : Pl E) : GLw a w × GLw b w → ℂ :=
  (((iwGL a w).prod (iwGL b w) : Subgroup (GLw a w × GLw b w)) : Set (GLw a w × GLw b w)).indicator
    fun _ => ((((iwGL a w).prod (iwGL b w)).relIndex ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) : ℕ) : ℂ)
def mpow (w : Pl E) (f : GLw a w × GLw b w → ℂ) : ℕ → GLw a w × GLw b w → ℂ
  | 0 => lone2 a b w
  | k + 1 => mconv f (mpow w f k)
def admitted (n a : ℕ) (s : Finset (Fin (n / 2))) : Prop :=
  s.card = a / 2 ∧ sᶜ.card = (n - a) / 2 ∧ a % 2 + (n - a) % 2 = n % 2 ∧
    (symIdx n (a % 2 = 1) s).card = a ∧ (symIdx n ((n - a) % 2 = 1) sᶜ).card = n - a
def entT (n : ℕ) (w : Pl E) (ϖ : (w.adicCompletion E)ˣ) (a : ℕ) {J : Type} [Fintype J] (c : J → ℂ) (x : J → Fin n → ℤ)
    (s : Finset (Fin (n / 2))) (y : GLw a w × GLw (n - a) w) : ℂ :=
  if h : admitted n a s then
    ∑ j, c j * (-qh w) ^ (-vRes n a (lOf (x j)) s) *
      dcos a w (tdiag ϖ (restr (x j) _ h.2.2.2.1)) y.1 * dcos (n - a) w (tdiag ϖ (restr (x j) _ h.2.2.2.2)) y.2
  else 0
def cR (n a : ℕ) (w : Pl E) (b : GLw n w) : ℂ :=
  (((iwU n w b).relIndex (KL n w) : ℕ) : ℂ)⁻¹ * ((iwGL a w).relIndex (GlobalTheory.LFun.KGL w a) : ℕ) *
    ((iwGL (n - a) w).relIndex (GlobalTheory.LFun.KGL w (n - a)) : ℕ)
def MatchT : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E →
    ∀ w : Pl E, ¬ IsSplitAt w → ∀ (n a : ℕ), a ≤ n → ∀ (b : GLw n w), IsWitt n w b →
    ∀ ϖ : (w.adicCompletion E)ˣ, IsUnifAt ϖ → ∀ (J : Type) [Fintype J] (c : J → ℂ) (x : J → Fin n → ℤ),
      (∀ j, StrictAnti (x j) ∧ Cone (lOf (x j))) → ∀ k : ℕ, 1 ≤ k →
      Match n a (n - a) w 1 (lpow (iwU n w b) (fun γ => ∑ j, c j * fU n w b ϖ (lOf (x j)) γ) k)
        (fun y => cR n a w b ^ k * ∑ s, mpow w (entT n w ϖ a c x s) k y)
def FUMul : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ w : Pl E, ¬ IsSplitAt w → ∀ (n : ℕ) (b : GLw n w),
    IsWitt n w b → ∀ ϖ : (w.adicCompletion E)ˣ, IsUnifAt ϖ → ∀ l l' : Fin (n / 2) → ℤ, Cone l → Cone l' →
      lconv (fU n w b ϖ l) (fU n w b ϖ l') = fun γ => (((iwU n w b).relIndex (KL n w) : ℕ) : ℂ)⁻¹ * fU n w b ϖ (l + l') γ
def DcosMul : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (ϖ : (w.adicCompletion E)ˣ), IsUnifAt ϖ →
    ∀ (a b : ℕ) (x x' : Fin a → ℤ) (y y' : Fin b → ℤ), Antitone x → Antitone x' → Antitone y → Antitone y' →
      mconv (fun m : GLw a w × GLw b w => dcos a w (tdiag ϖ x) m.1 * dcos b w (tdiag ϖ y) m.2)
        (fun m => dcos a w (tdiag ϖ x') m.1 * dcos b w (tdiag ϖ y') m.2) =
      fun m => ((((iwGL a w).prod (iwGL b w)).relIndex ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) : ℕ) : ℂ)⁻¹ *
        (dcos a w (tdiag ϖ (x + x')) m.1 * dcos b w (tdiag ϖ (y + y')) m.2)
def MatchLin : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (w : Pl E) (μ : (w.adicCompletion E)ˣ →* ℂˣ)
    (J : Type) [Fintype J] (c : J → ℂ) (f : J → UL n w → ℂ) (φ : J → GLw a w × GLw b w → ℂ),
    (∀ j, Continuous (f j) ∧ HasCompactSupport (f j) ∧ Continuous (φ j) ∧ HasCompactSupport (φ j)) →
    (∀ j, Match n a b w μ (f j) (φ j)) → Match n a b w μ (fun γ => ∑ j, c j * f j γ) (fun y => ∑ j, c j * φ j y)
def MatchTOf : Prop := M4 → FUMul → DcosMul → MatchLin → MatchT
def CtMul : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a : ℕ) (ha : a ≤ n) (w : Pl E), IsSplitAt w →
    ∀ μ : (w.adicCompletion E)ˣ →* ℂˣ, (∀ u : (w.adicCompletion E)ˣ, ordL (u : w.adicCompletion E) = 0 → μ u = 1) →
    ∀ f g : UL n w → ℂ, IsHecke (KL n w) f → IsHecke (KL n w) g →
      ctMu (Nat.add_sub_cancel' ha) w μ (lconv f g) =
        mconv (ctMu (Nat.add_sub_cancel' ha) w μ f) (ctMu (Nat.add_sub_cancel' ha) w μ g)
def MatchSplit : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a : ℕ) (ha : a ≤ n) (w : Pl E), IsSplitAt w →
    ∀ μ : (w.adicCompletion E)ˣ →* ℂˣ, (∀ u : (w.adicCompletion E)ˣ, ordL (u : w.adicCompletion E) = 0 → μ u = 1) →
    ∀ f : UL n w → ℂ, IsHecke (KL n w) f → ∀ k : ℕ, 1 ≤ k →
      Match n a (n - a) w μ (lpow (KL n w) f k) (mconv (ctMu (Nat.add_sub_cancel' ha) w μ f)
        (Nat.rec (ctMu (Nat.add_sub_cancel' ha) w μ (lone (KL n w))) (fun _ g => mconv (ctMu (Nat.add_sub_cancel' ha) w μ f) g) (k - 1)))
def MatchSplitOf : Prop := M3 → CtMul → MatchSplit
end PositivityTheory.Rg.BcB.F.MT
end


