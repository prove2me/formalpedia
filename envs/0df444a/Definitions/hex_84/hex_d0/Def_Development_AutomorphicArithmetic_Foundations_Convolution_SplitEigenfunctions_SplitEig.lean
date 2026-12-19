-- Prove2me | Definitions.hex_84.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SplitEig
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SplitEig
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:59:11.754288+00:00
-- url     : https://prove2.me/theorems/84d02dda-06b1-5f57-8216-9716b4b18066
-- title:
--   Split Eig
-- statement:
--   Definitions and structural lemmas for Split Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/SplitEig.lean

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_cf.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SplitDescentOfImagQuadDescent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_4b.hex_02.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_neg
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_95.Thm_GroundTheory_Automorphic_Sobolev_OpBound_neg
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.V.Z.Bc
open UpperTheory.V.Af.Smo (Eig EigAt)
open scoped Classical
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
section Objects
variable {E : Type} [Field E] [NumberField E]
structure Bd (Ψ : GL (Fin 2) (A E) → ℂ) : Prop where
  cont : Continuous Ψ
  left : ∀ γ g, Ψ (ratGL E 2 γ * g) = Ψ g
  bdd : ∀ C : Set (GL (Fin 2) (A E)), IsCompact C → ∃ B : ℝ, ∀ h : G1 E, ∀ k ∈ C, ‖Ψ (gl h * k)‖ ≤ B
def PosC (Ψ : GL (Fin 2) (A E) → ℂ) : Prop := ∀ s g, Ψ (GroundTheory.Automorphic.Reduction.centralSection E 2 s * g) = Ψ g
variable [IsTotallyComplex E]
structure InvPair (V V' : Submodule ℂ (Sm E 2)) (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) : Prop where
  st : IsStable V
  st' : IsStable V'
  fin : ∀ k (x : V) (y : V'), B ⟨act (.fin k) x.1, st _ _ x.2⟩ ⟨act (.fin k) y.1, st' _ _ y.2⟩ = B x y
  cpt : ∀ k (x : V) (y : V'), B ⟨act (.cpt k) x.1, st _ _ x.2⟩ ⟨act (.cpt k) y.1, st' _ _ y.2⟩ = B x y
  lie : ∀ X (x : V) (y : V'), B ⟨act (.lie X) x.1, st _ _ x.2⟩ y + B x ⟨act (.lie X) y.1, st' _ _ y.2⟩ = 0
end Objects
def MeanLaws : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : MeasE E) (Ψ : GL (Fin 2) (A E) → ℂ), Bd Ψ →
  (∀ y, IntegrableOn (fun h => Ψ (gl h * y)) N.D N.μ) ∧ (Continuous fun y => mean N fun x => Ψ (x * y)) ∧
  (∀ (h : G1 E) y, (mean N fun x => Ψ (x * (gl h * y))) = mean N fun x => Ψ (x * y)) ∧
  ∀ γ y, (mean N fun x => Ψ (x * (ratGL E 2 γ * y))) = mean N fun x => Ψ (x * y)
def UILaws : Prop := ∀ (E : Type) [Field E] [NumberField E] (β : (A E)ˣ → ℂ), Continuous β →
  (∀ (e : Eˣ) t, β (IdeleGroup.diagonal E e * t) = β t) →
  IntegrableOn (fun z : IdeleGroup.normOneSubgroup E => β (z : IdeleGroup E)) (normOneFundamentalDomain E) (normOneMeasure E) ∧
  (∃ B : ℝ, ∀ t : (A E)ˣ, ab t = 1 → ‖β t‖ ≤ B) ∧ ∀ d : (A E)ˣ, ab d = 1 → (UI fun t => β (t * d)) = UI β
def IILaws : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : MeasE E) (Ψ : GL (Fin 2) (A E) → ℂ), Bd Ψ →
  (∀ Ψ', Bd Ψ' → ∀ c : ℂ, (II N fun x => Ψ x + c * Ψ' x) = II N Ψ + c * II N Ψ') ∧
  (PosC Ψ → ∀ g, (II N fun x => Ψ (x * g)) = II N Ψ)
def IILie : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : MeasE E) (Φ φ : Sm E 2) (X),
  (Bd fun x => Φ.1 x * φ.1 x) → (PosC fun x => Φ.1 x * φ.1 x) → (Bd fun x => (act (.lie X) Φ).1 x * φ.1 x) →
  (Bd fun x => Φ.1 x * (act (.lie X) φ).1 x) →
  (II N fun x => (act (.lie X) Φ).1 x * φ.1 x) + (II N fun x => Φ.1 x * (act (.lie X) φ).1 x) = 0
def SpanGrow : Prop := All fun E _ _ _ _ W M _ _ => ∀ π : TR.CuspSub ℚ 2, ∀ Φ ∈ span W M π,
  ∀ C : Set (GL (Fin 2) (A E)), IsCompact C → ∀ c : ℝ, 0 < c → ∃ (r : ℕ) (B : ℝ), ∀ b a, ∀ k ∈ C, c ≤ ab a →
    ‖Φ.1 (gl (nU b * mD a) * k)‖ ≤ B * ab a ^ r
def ProdBd : Prop := All fun _ _ _ _ _ W M _ P => ∀ π : TR.CuspSub ℚ 2, ∀ Φ ∈ span W M π, ∀ φ ∈ P.V,
  (Bd fun x => Φ.1 x * φ.1 x) ∧ (PosInv π → GlobalTheory.DiscSpec.IsNormalised P → PosC fun x => Φ.1 x * φ.1 x)
def KillW : Prop := ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (Φ : GL (Fin 2) (A E) → ℂ), Continuous Φ →
  (∀ γ g, Φ (ratGL E 2 γ * g) = Φ g) → (∀ h, WE D Φ h = 0) → ∀ (h : G1 E) g, Φ (gl h * g) = Φ g
def PairEx : Prop := All fun _ _ _ _ D W M N P => GlobalTheory.DiscSpec.IsNormalised P → ∀ π : TR.CuspSub ℚ 2, PosInv π →
  ∃ B : span W M π →ₗ[ℂ] P.V →ₗ[ℂ] ℂ, InvPair _ _ B ∧ (∀ x y, B x y = II N fun g => x.1.1 g * y.1.1 g) ∧
    ∀ x : span W M π, (∀ h, WE D x.1.1 h = 0) → B x = 0
def SplitEig : Prop := All fun E _ _ _ D W M _ _ => ∀ π : TR.CuspSub ℚ 2, ∀ Φ ∈ span W M π, ∀ (v : P ℚ) (w : P E), SplitAt v w →
  ∀ B, π.HasSat v B → Fix w Φ.1 → EigAt w B (WE D Φ.1)
def SatPair : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (V : Submodule ℂ (Sm E 2)) (Q : CuspSub E 2)
  (B : V →ₗ[ℂ] Q.V →ₗ[ℂ] ℂ), InvPair V Q.V B → B ≠ 0 → ∀ (w : P E) (T : V →ₗ[ℂ] (GL (Fin 2) (A E) → ℂ)),
  (∀ x : V, ∀ᶠ y in 𝓝 (1 : GL (Fin 2) (Kv w)), ∀ g, x.1.1 (g * lc w y) = x.1.1 g) →
  (∀ (x x' : V) y, (∀ g, x'.1.1 g = x.1.1 (g * lc w y)) → ∀ g, T x' g = T x (g * lc w y)) → (∀ x, T x = 0 → B x = 0) →
  ∀ C C' : Multiset ℂˣ, (∀ x : V, Fix w x.1.1 → EigAt w C (T x)) → (CG.mk Q).HasSat w C' → C' = C.map (·⁻¹)
def InfPair : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (V : Submodule ℂ (Sm E 2)) (Q : CuspSub E 2)
  (B : V →ₗ[ℂ] Q.V →ₗ[ℂ] ℂ), InvPair V Q.V B → B ≠ 0 → ∀ (τ : E →+* ℂ) (m m' : Multiset ℂ), m.card = 2 →
  (∀ u, ∀ Φ ∈ V, cap τ u Φ = (m.map (u + ·)).prod • Φ) → Q.HasInfChar τ m' → m' = m.map Neg.neg
def CharSel : Prop := ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (β : (A E)ˣ → ℂ), Continuous β →
  (∀ (e : Eˣ) t, β (IdeleGroup.diagonal E e * t) = β t) →
  (UI fun z => β (z * (Units.map (D.bar : A E →* A E) z)⁻¹)) ≠ 0 →
  ∃ χ : HChar E, (∀ z : (A E)ˣ, χ.1 (z * (Units.map (D.bar : A E →* A E) z)⁻¹) = 1) ∧
    (∀ z : (A E)ˣ, (∃ s, Matrix.GeneralLinearGroup.scalar (Fin 2) z = GroundTheory.Automorphic.Reduction.centralSection E 2 s) → χ.1 z = 1) ∧
    (UI fun t => ((χ.1 t : ℂˣ) : ℂ) * β t) ≠ 0
def CharDown : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (D : Dat ℚ E) (χ : HChar E),
  (∀ z : (A E)ˣ, χ.1 (z * (Units.map (D.bar : A E →* A E) z)⁻¹) = 1) → ∃ χ₀ : HChar ℚ, ∀ z : (A E)ˣ, χ.1 z = χ₀.1 (ideleNorm ℚ E z)
def FinS : Prop := All fun E _ _ _ D W M N P => GlobalTheory.DiscSpec.IsNormalised P → ∀ π : TR.CuspSub ℚ 2, PosInv π →
  (∃ f ∈ π.V, ∃ ph ∈ Fock D.δ, ∃ φ ∈ P.V, (II N fun x => lift W M f.1 ph x * φ.1 x) ≠ 0) →
  ∃ π' : TR.CuspSub ℚ 2, SplitBC π'.HasSat (CG.mk P).HasSat ∧
    ∀ τ m, P.HasInfChar τ m → π'.HasInfChar (InfinitePlace.mk (τ.comp (algebraMap ℚ E))) m
def DownN : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E], Module.finrank ℚ E = 2 → ∀ P : CuspSub E 2,
  GlobalTheory.DiscSpec.IsNormalised P → ConjInv P → ∃ π' : TR.CuspSub ℚ 2, SplitBC π'.HasSat (CG.mk P).HasSat ∧
    ∀ τ m, P.HasInfChar τ m → π'.HasInfChar (InfinitePlace.mk (τ.comp (algebraMap ℚ E))) m
end UpperTheory.ConvolutionTheory.RankTwoDescent
end


