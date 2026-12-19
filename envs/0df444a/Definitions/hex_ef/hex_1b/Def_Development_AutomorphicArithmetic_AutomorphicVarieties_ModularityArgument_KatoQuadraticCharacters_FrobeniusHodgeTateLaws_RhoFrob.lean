-- Prove2me | Definitions.hex_ef.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_RhoFrob
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_RhoFrob
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T16:37:53.318094+00:00
-- url     : https://prove2.me/theorems/ef1bfeee-cff7-5e20-93e0-96090ee75ddb
-- title:
--   Rho Frob
-- statement:
--   Definitions and structural lemmas for Rho Frob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/RhoFrob.lean

import Mathlib
import Definitions.hex_f7.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaElementsUnramifiedOrdinaryOfEulerSystemInert
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CycMOfNot
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
namespace UpperTheory.V.Z.Kato.Joint
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
def cyc1 (l : ℕ) [Fact l.Prime] (s : G ℚ Ω) : ZMod l := ((((cycMod (F := ℚ) (Ω := Ω) l 1 s : ZMod (l ^ 1))).val : ℕ) : ZMod l)
open Classical in

def Expl (ι : Qbar l ≃+* ℂ) (e : ℕ) (A : ValuationSubring Ω) (c : Coef l) (Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l)
    (j : Ω →+* Qbar l) (s : ℂ) (u w : ℤ → ℂ) (α : ℂ) (B : ℕ) (cc : ℕ → ℂ) (n : ℕ) (β : Fin n → Qbar l) (t : Fin n → ℕ) : Prop :=
  ∃ (κ : Qbar l) (v : ℕ → Qbar l) (m₀ c₀ : ℕ), κ ≠ 0 ∧ (∀ m, ‖v m‖ = 1 ∧ Cg m (v (m + 1)) (v m)) ∧
    HTLawCsOfCoef A c Z j m₀ c₀ fun m ψ' z => if ψ' (-1) = ι.symm s then
      v m * κ * ι.symm α ^ m * ((∑ i, β i * ψ'⁻¹ (t i : ZMod (l ^ m))) * (∑ b : (ZMod (l ^ m))ˣ, ψ' b * z ^ (b : ZMod (l ^ m)).val) *
        ι.symm (GlobalTheory.EisM.mesMu (2 * e + 1) l u w α B cc m fun y => ι (ψ' y))) else 0
def Meas3 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ) (e : ℕ) (s : ℂ) (u w : ℤ → ℂ) (ψ : DirichletCharacter ℂ l) (α : ℂ) (B : ℕ)
    (c : ℕ → ℂ) (v : ℂ) (n : ℕ) (β : Fin n → Qbar l) (t : Fin n → ℕ), l ≠ 2 → 1 ≤ e → s = (-1) ^ e * ψ (-1) →
    GlobalTheory.EisM.MeasMu ι e s u w ψ α B c v → v ≠ 0 → (∀ i, ¬ l ∣ t i) →
    (∑ i, ι (β i) * ψ⁻¹ (t i : ZMod l) * (t i : ℂ) ^ e) ≠ 0 →
    ∃ (cO : Coef l) (L : PowerSeries (Qbar l)) (κ : Qbar l) (φ : DirichletCharacter (Qbar l) l) (n₀ r₁ : ℕ), κ ≠ 0 ∧
      (∀ n, L.coeff n ∈ cO.O) ∧ (∀ x : ZMod l, ι (φ x) = ψ⁻¹ x) ∧
      (∀ m, 1 ≤ m → ∀ ψ' : DirichletCharacter (Qbar l) (l ^ m), ψ' (-1) = ι.symm s → ∀ z : Qbar l, IsPrimitiveRoot z (l ^ m) →
        Cg (2 * m) (∑ b : (ZMod (l ^ m))ˣ, ψ' b * tval L (l ^ (3 * m)) (z ^ (b : ZMod (l ^ m)).val))
          (κ * (∑ i, β i * ψ'⁻¹ (t i : ZMod (l ^ m))) * (∑ b : (ZMod (l ^ m))ˣ, ψ' b * z ^ (b : ZMod (l ^ m)).val) *
            ι.symm (GlobalTheory.EisM.mesMu (2 * e + 1) l u w α B c m (fun y => ι (ψ' y))))) ∧
      (∀ m, 1 ≤ m → ∀ ψ' : DirichletCharacter (Qbar l) (l ^ m), ψ' (-1) = -ι.symm s → ∀ z : Qbar l, IsPrimitiveRoot z (l ^ m) →
        Cg (2 * m) (∑ b : (ZMod (l ^ m))ˣ, ψ' b * tval L (l ^ (3 * m)) (z ^ (b : ZMod (l ^ m)).val)) 0) ∧
      ∀ r, r₁ ≤ r → 1 ≤ r → ∀ ξ : Qbar l, IsPrimitiveRoot ξ (l ^ r) →
        ¬ Cg (n₀ + r) (∑ x ∈ (Finset.range (l ^ r)).filter (fun x => ¬ l ∣ x), φ (x : ZMod l) * ((x : Qbar l) ^ e) * mass L r ξ x) 0
def JEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A →
    (l : Ω) ∈ A.nonunits ∧ ∃ j : Ω →+* Qbar l, ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1
def CoefUb : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (c c' : Coef l) (F : Finset (Qbar l)), (∀ x ∈ F, ‖x‖ ≤ 1) →
    ∃ c'' : Coef l, c.O ≤ c''.O ∧ c'.O ≤ c''.O ∧ ∀ x ∈ F, x ∈ c''.O
def Mono : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (c c' : Coef l), c.O ≤ c'.O →
    (∀ (W : R2 Ω l) y S', Sys W c y S' → Sys W c' y S') ∧
    (∀ (A : ValuationSubring Ω) ν Z, IwSys2 c A ν Z → IwSys2 c' A ν Z) ∧
    ∀ (A : ValuationSubring Ω) Z j m₀ c₀ Rhs, HTLawCsOfCoef A c Z j m₀ c₀ Rhs → HTLawCsOfCoef A c' Z j m₀ c₀ Rhs
def PsiEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (χ : G ℚ Ω →* (Qbar l)ˣ),
    KillsMu l χ → ∃ ψ : DirichletCharacter ℂ l, ∀ s, (χ s : Qbar l) = ι.symm (ψ (cyc1 l s))
def FrobU : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω)
    (W : R2 Ω l), Nf e S A W → (∃ σ ∈ Dec (F := ℚ) A, IsFrob A l σ) ∧ (∀ s ∈ Dec (F := ℚ) A, ‖mat W s 1 1‖ = 1) ∧
      ∀ s : G ℚ Ω, ‖eps l s‖ = 1
def RhoFrob : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ) (S : Finset Pl)
    (A : ValuationSubring Ω) (W : R2 Ω l) (g : Newform (2 * e + 1)) (χ : G ℚ Ω →* (Qbar l)ˣ), Nf e S A W → KillsMu l χ →
    g.Att ι (tw W (cycBar ℚ Ω l ^ (-(e : ℤ)) * (dt W)⁻¹ * χ)) → ∀ ρ : G ℚ Ω →* GL (Fin 2) (Qbar l),
    (∀ s, (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) = (eps l s ^ e * (χ s : Qbar l)⁻¹) • mat W s) →
    (∃ S0 : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S0 → ∀ s, FrobAt q s →
      Matrix.trace (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) = ι.symm (g.a q) ∧
      Matrix.det (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) = (q : Qbar l) ^ (2 * e) * ι.symm (g.χ (q : ZMod g.M))) ∧
    ∀ V : Submodule (Qbar l) (Fin 2 → Qbar l), (∀ s v, v ∈ V → (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def DetIne : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ) (S : Finset Pl)
    (A : ValuationSubring Ω) (W : R2 Ω l) (g : Newform (2 * e + 1)) (χ : G ℚ Ω →* (Qbar l)ˣ), Nf e S A W → KillsMu l χ →
    ¬ l ∣ g.M → g.Att ι (tw W (cycBar ℚ Ω l ^ (-(e : ℤ)) * (dt W)⁻¹ * χ)) → ∀ s ∈ Ine (F := ℚ) A, dt W s = χ s ^ 2
def Unif : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (f : G ℚ Ω → Qbar l), Continuous f →
    ∀ δ : ℝ, 0 < δ → ∃ E0 : Finset Ω, ∀ s s' : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E0, s' x = x) → ‖f (s * s') - f s‖ < δ
def HatW : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (N : ℕ) [NeZero N] (θ : DirichletCharacter ℂ N), l ≠ 2 →
    (∃ x : ZMod N, GlobalTheory.EisM.hat θ (x.val : ℤ) ≠ 0) ∧ (∀ d : ℤ, ‖ι.symm (GlobalTheory.EisM.hat θ d / 2)‖ ≤ 1) ∧
      ∀ d : ℤ, GlobalTheory.EisM.hat θ d = GlobalTheory.EisM.hat θ (((d : ZMod N).val : ℕ) : ℤ)
def PinOf : Prop := Meas3 → CoefUb → Mono →
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ) (A : ValuationSubring Ω) (W : R2 Ω l)
    (c : Coef l) (ν : G ℚ Ω → (Qbar l)ˣ) (Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l) (j : Ω →+* Qbar l) (u w : ℤ → ℂ)
    (ψ : DirichletCharacter ℂ l) (α : ℂ) (B : ℕ) (cc : ℕ → ℂ) (v : ℂ) (n : ℕ) (β : Fin n → Qbar l) (t : Fin n → ℕ),
    l ≠ 2 → 1 ≤ e → ‖ι.symm α‖ = 1 → (∀ x ∈ A, ‖j x‖ ≤ 1) → (∀ s ∈ Ine (F := ℚ) A, ν s = 1) →
    (∃ σ ∈ Dec (F := ℚ) A, IsFrob A l σ ∧ ‖(ν σ : Qbar l)‖ = 1) →
    GlobalTheory.EisM.MeasMu ι e ((-1) ^ e * ψ (-1)) u w ψ α B cc v → v ≠ 0 → (∀ i, ¬ l ∣ t i) →
    (∑ i, ι (β i) * ψ⁻¹ (t i : ZMod l) * (t i : ℂ) ^ e) ≠ 0 →
    Expl ι e A c Z j ((-1) ^ e * ψ (-1)) u w α B cc n β t →
    ∃ c' : Coef l, c.O ≤ c'.O ∧ Pin7 e A W c' ν (GlobalTheory.K4.chiK l fun x => ι.symm (ψ x)) Z
def smB (k c d : ℕ) (a b : Qbar l) : Fin 4 → Qbar l :=
  ![(c : Qbar l) ^ 2 * (d : Qbar l) ^ 2, -((c : Qbar l) ^ ((3 : ℤ) - k) * a * (d : Qbar l) ^ 2), -((c : Qbar l) ^ 2 * (d * b)),
    (c : Qbar l) ^ ((3 : ℤ) - k) * a * (d * b)]
def smT (N c d : ℕ) : Fin 4 → ℕ := ![N, N * c, N * d, N * c * d]
def SmNz : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (e N c d : ℕ) (ψ : DirichletCharacter ℂ l) (a b : ℂ), ¬ l ∣ N → 0 < N → 0 < c → 0 < d →
    ¬ l ∣ c → ¬ l ∣ d → ‖a‖ = 1 → (∀ z : ℂ, ‖z‖ = 1 → (c : ℂ) ^ e ≠ z) → (d : ℂ) ^ 2 ≠ (d : ℂ) ^ (e + 1) * (b * ψ d ^ (-1 : ℤ)) →
    (∀ i, ¬ l ∣ smT N c d i) ∧
      (∑ i, ι (smB (2 * e + 1) c d (ι.symm a) (ι.symm b) i) * ψ⁻¹ (smT N c d i : ZMod l) * (smT N c d i : ℂ) ^ e) ≠ 0
end UpperTheory.V.Z.Kato.Joint
end


