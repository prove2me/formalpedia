-- Prove2me | Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T14:59:00.489487+00:00
-- url     : https://prove2.me/theorems/e9125770-b985-55d8-b325-11d92515efa1
-- title:
--   ATrans
-- statement:
--   Definitions and structural lemmas for ATrans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/ATrans.lean

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Theorems.hex_51.hex_fd.Thm_Formalism_FourierDecayAlt_P_Fr3_zc
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
namespace UpperTheory.Esk
abbrev K0 (F : Type) [Field F] [NumberField F] : Subgroup (GF F) := Kc (F := F) fun _ => 0
def rowF {F : Type} [Field F] [NumberField F] (s : Fin 2 → F) (x : GF F) : Fin 2 → Af F := (fun i => algebraMap F (Af F) (s i)) ᵥ* x.val
abbrev sg {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (v : InfinitePlace F) : F →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)
def AMem : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : GF F, g ∈ K0 F ↔ (∀ i j, g.val i j ∈ Ohat F) ∧ ∀ i j, (g⁻¹ : GF F).val i j ∈ Ohat F) ∧
  (∀ x : Af F, x ∈ Ohat F ↔ ∀ w : Pl F, Valued.v (pLoc F w x) ≤ 1) ∧
  (∀ c : Pl F → ℕ, Kc c ≤ K0 F) ∧ (∀ (c : Pl F → ℕ) (h : GF F), h ∈ Hc c ↔ ∃ k ∈ Kc c, ∃ z, h = k * zc F z) ∧
  (∀ k ∈ K0 F, ∀ w : Pl F, Valued.v (pLoc F w ((Matrix.GeneralLinearGroup.det k : (Af F)ˣ) : Af F)) = 1 ∧
    max (Valued.v (pLoc F w (k.val 1 0))) (Valued.v (pLoc F w (k.val 1 1))) = 1) ∧
  (∀ t : F, IsIntegral ℤ t ↔ algebraMap F (Af F) t ∈ Ohat F) ∧
  (∀ g : GF F, ∃ N : ℕ, N ≠ 0 ∧ ∀ i j, (N : Af F) * g.val i j ∈ Ohat F) ∧
  ∀ u : (Af F)ˣ, (∀ w : Pl F, Valued.v (pLoc F w (u : Af F)) = 1) → zc F u ∈ K0 F ∧ ∀ t ∈ Ohat F, aff u t ∈ K0 F
def AIw : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : GF F), ∃ (d a : (Af F)ˣ) (u : Af F), ∃ k ∈ K0 F, x = zc F d * aff a u * k
def AMono : Prop := ∀ (F : Type) [Field F] [NumberField F] (t t' : (Af F)ˣ),
  (∀ w : Pl F, Valued.v (pLoc F w (t : Af F)) ≤ Valued.v (pLoc F w (t' : Af F))) → absF t ≤ absF t'
def ARow : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 2 → F) (x : GF F),
  (s ≠ 0 → ∃ t : (Af F)ˣ, ∃ k ∈ K0 F, ∀ i, rowF s x i = t * k.val 1 i) ∧
  ∀ t : (Af F)ˣ, ∀ k ∈ K0 F, (∀ i, rowF s x i = t * k.val 1 i) → nF s x = absF t
def ACls : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ T : Finset (Af F)ˣ, ∀ z : (Af F)ˣ, ∃ (y : Fˣ) (u : (Af F)ˣ), ∃ r ∈ T,
  (∀ w : Pl F, Valued.v (pLoc F w (u : Af F)) = 1) ∧ z = ratU F y * r * u
def AAdd : Prop := ∀ (F : Type) [Field F] [NumberField F] (t : (Af F)ˣ) (u : Af F), ∃ y : F,
  ((t⁻¹ : (Af F)ˣ) : Af F) * (u - algebraMap F (Af F) y) ∈ Ohat F
def ABnf : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ S : Finset (GF F), ∀ x : GF F, ∃ b : GL (Fin 2) F, b 1 0 = 0 ∧
  ∃ x' ∈ S, ∃ k ∈ K0 F, jF F b * x = x' * k
def AOrb : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → ∀ x : GF F, ∃ S : Finset (GF F),
  ∀ k ∈ K0 F, ∃ x' ∈ S, ∃ h ∈ Kc c, k * x = x' * h
def ABnfH : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → ∃ S : Finset (GF F), ∀ x : GF F,
  ∃ b : GL (Fin 2) F, b 1 0 = 0 ∧ ∃ x' ∈ S, ∃ h ∈ Kc c, jF F b * x = x' * h
def AMink : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∃ C : ℝ, 0 < C ∧ ∀ z : InfinitePlace F → ℂ, (∀ v, (z v).im ≠ 0) →
  ∃ s : Fin 2 → F, s ≠ 0 ∧ (∀ i, IsIntegral ℤ (s i)) ∧ ∀ v, ‖(sg v (s 0) : ℂ) * z v + (sg v (s 1) : ℂ)‖ ^ 2 ≤ C * |(z v).im|
def AUnit : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∃ C : ℝ, 0 < C ∧ ∀ y : InfinitePlace F → ℝ, (∀ v, y v ≠ 0) →
  ∃ u : F, u ≠ 0 ∧ IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹ ∧ ∀ v v', |sg v u * y v| ≤ C * |sg v' u * y v'|
def ATrans : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∃ C : ℝ, 0 < C ∧ ∀ x : InfinitePlace F → ℝ,
  ∃ t : F, IsIntegral ℤ t ∧ ∀ v, |x v + sg v t| ≤ C
end UpperTheory.Esk


