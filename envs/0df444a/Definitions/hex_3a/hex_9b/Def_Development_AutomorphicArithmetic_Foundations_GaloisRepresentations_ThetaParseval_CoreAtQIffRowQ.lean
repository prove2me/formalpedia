-- Prove2me | Definitions.hex_3a.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CoreAtQIffRowQ
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CoreAtQIffRowQ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T16:12:13.764316+00:00
-- url     : https://prove2.me/theorems/3a9b13e0-7ba5-52d3-8e28-85447e106f24
-- title:
--   Core At QIff Row Q
-- statement:
--   Definitions and structural lemmas for Core At QIff Row Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/CoreAtQIffRowQ.lean

import Mathlib
import Definitions.hex_e5.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_AllCoreOf
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DenseSplitFrobInvAway
import Theorems.hex_74.hex_72.Thm_Formalism_CountingSumsFrames_GoodRankMultinomialDepth_split
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_82.hex_11.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_split
import Theorems.hex_74.hex_05.Thm_Formalism_L2_SG_Pf_RedBasicsPf_dense
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_PrincipalCompletion_dense
import Theorems.hex_a9.hex_59.Thm_GlobalTheory_Published_ChebotarevDegreeOne_dense
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_ZM_OpenFamily_Covered_dense
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_db.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_split
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso tw)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.TP
open Sub
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
variable (Ω l) in

structure GoodGuard (Q : HeightOneSpectrum (𝓞 E) → Prop) : Prop where
  split : ∀ w, Q w → IsSplitAt w
  dense : ∀ S : Set (HeightOneSpectrum (𝓞 E)), S.Finite →
    Dense {g : G E Ω | ∃ w : HeightOneSpectrum (𝓞 E), w ∉ S ∧ Q w ∧ ((l : ℕ) : 𝓞 E) ∉ w.asIdeal ∧
      ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧ IsFrob A (normV w) g⁻¹}
variable (Ω) in

def CoreAtQ (Q : HeightOneSpectrum (𝓞 E) → Prop) (ι : Qbar l ≃+* ℂ) (m : ℕ) : Prop :=
  ∀ U : Submodule ℂ (UA E m → ℂ), IsAutRepU U → ∀ lam : (E →+* ℂ) → DomWeight m, (∀ τ, HasWeightAt U τ (lam τ)) →
    ∃ r : G E Ω →* GL (Fin m) (Qbar l), Continuous r ∧ IsSSRep r ∧
      ∀ w B, Q w → GlobalTheory.Row9.SatU U w B → ∀ c, GlobalTheory.Row9.SphG c ι r w B fun τ => infOfWeight (lam τ)
omit [IsAlgClosure E Ω] in

def WeakQ (Q : HeightOneSpectrum (𝓞 E) → Prop) (ι : Qbar l ≃+* ℂ) {a : ℕ} (U : Submodule ℂ (UA E a → ℂ))
    (r : G E Ω →* GL (Fin a) (Qbar l)) : Prop :=
  Continuous r ∧ IsSSRep r ∧ ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
    Q w → ∀ B, SatU U w B → FrobEig ι r w (algSat a (normV w) B)
variable (Ω) in

def RowQ (Q : HeightOneSpectrum (𝓞 E) → Prop) (ι : Qbar l ≃+* ℂ) (a : ℕ) : Prop :=
  ∀ (U : Submodule ℂ (UA E a → ℂ)), IsAutRepU U → ∀ lam : (E →+* ℂ) → DomWeight a, (∀ τ, HasWeightAt U τ (lam τ)) →
    (∃ r : G E Ω →* GL (Fin a) (Qbar l), WeakQ Q ι U r) ∧
    ∀ r : G E Ω →* GL (Fin a) (Qbar l), WeakQ Q ι U r → ∀ w, Q w → ∀ B, SatU U w B →
      Cl ι r w (algSat a (normV w) B) (GlobalTheory.GalDef.jumpsOf ι lam)
variable {Q : HeightOneSpectrum (𝓞 E) → Prop}
def SubtractQ : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (Q : HeightOneSpectrum (𝓞 E) → Prop), GoodGuard Ω l Q → ∀ n : ℕ,
    (∀ d, Odd d → CoreAtQ Ω Q ι d) → TwoUp E n → CoreAtQ Ω Q ι n
def AllCoreQ : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ), GlobalTheory.Row9.FieldOK l E → InertOK E → ∀ Q : HeightOneSpectrum (𝓞 E) → Prop, GoodGuard Ω l Q →
    (∀ d, Odd d → CoreAtQ Ω Q ι d) → ∀ n : ℕ, 1 ≤ n → CoreAtQ Ω Q ι n
end UpperTheory.Gal.TP
end


