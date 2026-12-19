-- Prove2me | Definitions.hex_9e.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_HfStmt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_HfStmt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T13:33:04.694647+00:00
-- url     : https://prove2.me/theorems/9ee8377b-be6c-522b-9ddd-cc9caf344a30
-- title:
--   Hf Stmt
-- statement:
--   Definitions and structural lemmas for Hf Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/HfStmt.lean

import Definitions.hex_b3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_1d.hex_72.Thm_Formalism_L2_Host_IsChiPsi_rat
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot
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
open NumberField IsDedekindDomain MeasureTheory Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Eis
open scoped Matrix
namespace UpperTheory.V.Br
def IsRot {F : Type} [Field F] (θ : TR.Rinf F) (h : GL (Fin 2) (TR.Rinf F)) : Prop :=
  (h : Matrix (Fin 2) (Fin 2) (TR.Rinf F)) =
    !![fun v => Real.cos (θ v), fun v => Real.sin (θ v); fun v => -Real.sin (θ v), fun v => Real.cos (θ v)]
def RotEig : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : TR.Sm F 2) (z : ℂ), (∀ v, TR.Eop v 0 1 φ - TR.Eop v 1 0 φ = z • φ) →
    ∀ θ h, IsRot θ h → ∀ g, φ.1 (g * TR.infGL F 2 h) = Complex.exp (z * ∑ v, (θ v : ℂ)) * φ.1 g
structure Moves {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (M : ℕ) (Z : Set (GA F 2)) : Prop where
  unip : ∀ (x : Ad F), ∀ g ∈ Z, aff 1 x * g ∈ Z
  rat : ∀ (a : Fˣ), ∀ g ∈ Z, aff (diagUnits F a) 0 * g ∈ Z
  pos : ∀ y : (TR.Rinf F)ˣ, (∀ v, 0 < y.val v) → ∀ g ∈ Z, TR.infGL F 2 (aff y 0) * g ∈ Z
  cent : ∀ (z : Ideles F), ∀ g ∈ Z, Matrix.GeneralLinearGroup.scalar (Fin 2) z * g ∈ Z
  lev : ∀ u ∈ KLev F 2 M, ∀ g ∈ Z, g * finGL F 2 u ∈ Z
  rot : ∀ θ h, IsRot θ h → ∀ g ∈ Z, g * TR.infGL F 2 h ∈ Z
def IwasawaA : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (g : GA F 2), ∃ (z y : Ideles F) (x : Ad F) (r : TR.Kinf F 2),
    ∃ u ∈ KLev F 2 1, g = Matrix.GeneralLinearGroup.scalar (Fin 2) z * aff y x * (TR.infGL F 2 (Unitary.toUnits r) * finGL F 2 u)
def CuspSet : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (M : ℕ), 1 ≤ M → ∃ S : Set (GA F 2), S.Finite ∧
    ∀ Z : Set (GA F 2), S ⊆ Z → Moves M Z → Z = Set.univ
def CtMoves : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [MeasurableSpace (NA F)] [BorelSpace (NA F)] (μ : Measure (NA F))
    [μ.IsAddHaarMeasure] (D : Set (NA F)), IsAddFundamentalDomain (ratN F 2 1) D μ → ∀ (k : ℕ) (c : Pl F → ℕ) (ω : HChar F),
    IsOfFinOrder ω → ∀ φ : TR.Sm F 2, IsHol k c ω φ → ∀ M : ℕ, (∀ u ∈ KLev F 2 M, TR.finRep F 2 u φ = φ) →
    Moves M {g | cterm μ D φ.1 g = 0}
def CtOne : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ (_ : MeasurableSpace (NA F)) (_ : BorelSpace (NA F)) (μ : Measure (NA F))
    (_ : μ.IsAddHaarMeasure) (D : Set (NA F)), IsAddFundamentalDomain (ratN F 2 1) D μ ∧
    ∀ φ : GA F 2 → ℂ, (∀ γ g, φ (ratGL F 2 γ * g) = φ g) → (∀ g, cterm μ D φ g = 0) → IsCuspidal φ
def HolCuspFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (c : Pl F → ℕ), {w | c w ≠ 0}.Finite → ∀ ω : HChar F, IsOfFinOrder ω →
    (∃ M : ℕ, 1 ≤ M ∧ ∀ φ : TR.Sm F 2, IsHol k c ω φ → ∀ u ∈ KLev F 2 M, TR.finRep F 2 u φ = φ) ∧
    FiniteDimensional ℂ (Submodule.span ℂ {φ : TR.Sm F 2 | IsHol k c ω φ ∧ TR.IsCuspForm φ})
end UpperTheory.V.Br


