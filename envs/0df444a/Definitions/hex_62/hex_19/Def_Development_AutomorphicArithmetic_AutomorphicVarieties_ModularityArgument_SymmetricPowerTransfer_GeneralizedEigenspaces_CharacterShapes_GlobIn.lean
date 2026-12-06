-- Prove2me | Definitions.hex_62.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_GlobIn
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_GlobIn
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:27:58.111638+00:00
-- url     : https://prove2.me/theorems/621925b7-38cb-5112-a5b1-142c20d7c0bf
-- title:
--   Glob In
-- statement:
--   Definitions and structural lemmas for Glob In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/CharacterShapes/GlobIn.lean

import Definitions.hex_7d.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_IsLevel
import Definitions.hex_79.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_QuaternionDoubleCosetIndicator
import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.So
section Grp
variable {G : Type} [Group G]
def DC (U : Subgroup G) (a : G) : Set G := {g | ∃ u ∈ U, ∃ u' ∈ U, g = u * a * u'}
def UF (U : Subgroup G) (a b : G) : Prop :=
  ∀ g : G, (g ∈ DC U (a * b) → ∃! y : G ⧸ U, y.out ∈ DC U a ∧ y.out⁻¹ * g ∈ DC U b) ∧
    ∀ y ∈ DC U a, y⁻¹ * g ∈ DC U b → g ∈ DC U (a * b)
abbrev dcF {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup G) (a : G) (φ : G → V) : G → V :=
  dc (rightReg ℂ G V) U U a φ
end Grp
variable {F : Type} [Field F] [NumberField F]
structure SD (Δ : F) where
  Sg : Finset (Pl F)
  s : ∀ v : Pl F, Kv v
  hs : ∀ v ∈ Sg, s v * s v = cv v Δ
  V : ∀ v : Pl F, Lev (Kv v)
  Ry : ∀ v : Pl F, Finset (Kv v)ˣ
  χ : ∀ v : Pl F, (Kv v)ˣ →* ℂˣ
abbrev ParN (F : Type) [Field F] [NumberField F] (n : ℕ) : Type := ∀ v : Pl F, Fin n → (Kv v)ˣ
abbrev Chs (F : Type) [Field F] [NumberField F] : Type := ∀ v : Pl F, (Kv v)ˣ →* ℂˣ
namespace SD
variable {Δ : F} (A : SD Δ)
open Classical in

def dat : Dat Δ where
  Sg := A.Sg
  S v := if h : v ∈ A.Sg then (A.V v).data (A.hs v h) (A.Ry v) (A.χ v) else ⟨∅, ⊤, ⊤, ⊤, 0, 0, 0, 1, 1, 1⟩
  χ := A.χ
structure Ok : Prop where
  real : IsTotallyReal F
  neg : ∀ σ : F →+* ℝ, σ Δ < 0
  ne : A.Sg.Nonempty
  off : ∀ v ∉ A.Sg, IsLoc (Ov v) (cv v Δ)
  chi : ∀ v, IsChi (Ov v) (cv v Δ) (A.χ v)
  ry : ∀ v ∈ A.Sg, (A.V v).IsSqReps (A.Ry v)
def DomS {n : ℕ} (d : ParN F n) : Prop := ∀ v ∈ A.Sg, Dom (d v)
def Cone (t : Dat.Par F) : Prop := ∀ v ∈ A.Sg, valuation (Kv v) (t v : Kv v) < valuation (Kv v) (unif (Kv v) : Kv v) ^ 2
def IsElG (g : GA Δ) (d : ParN F 3) : Prop := (∀ v (h : v ∈ A.Sg), eU (A.hs v h) (g.1 v) = dg (d v)) ∧ ∀ v ∉ A.Sg, g.1 v = 1
def IsElD (g : DA Δ) (d : ParN F 2) : Prop := (∀ v (h : v ∈ A.Sg), eD (A.hs v h) (g.1 v) = dg (d v)) ∧ ∀ v ∉ A.Sg, g.1 v = 1
def dS (t : Dat.Par F) : ParN F 2 := fun v => ![t v, (t v)⁻¹]
def sg (d : ParN F 3) : ParN F 3 := fun v => ![(d v 2)⁻¹, (d v 1)⁻¹, (d v 0)⁻¹]
open Classical in

def dG (t : Dat.Par F) (y : ∀ v : A.Sg, (Kv v.1)ˣ) : ParN F 3 :=
  fun v => ![t v * (unif (Kv v))⁻¹, if h : v ∈ A.Sg then y ⟨v, h⟩ else 1, (unif (Kv v))⁻¹]
open Classical in

def Ys : Finset (∀ v : A.Sg, (Kv v.1)ˣ) := Fintype.piFinset fun v => A.Ry v.1
open Classical in

def F0 (d : ParN F 3) (g : GA Δ) : ℂ :=
  ∏ᶠ v, if h : v ∈ A.Sg then (A.V v).unitaryDoubleCosetIndicator (d v) (eU (A.hs v h) (g.1 v)) else one (g.1 v ∈ KU (Ov v) _)
def exG (a : Chs F) (d : ParN F 3) : ℂ := ∏ v ∈ A.Sg, Dict.expo ![a v, 1, (a v)⁻¹] (d v)
def exS (a : Chs F) (t : Dat.Par F) : ℂ := ∏ v ∈ A.Sg, Dict.expo ![a v, 1] (dS t v)
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def EigG (φ : GA Δ → V) (a : Chs F) : Prop := ∀ d g, A.DomS d → A.IsElG g d → dcF A.dat.UG g φ = A.exG a d • φ
def EigS (U : Subgroup (SA Δ)) (φ : SA Δ → V) (a : Chs F) : Prop :=
  ∀ t (g : SA Δ), A.Cone t → A.IsElD g (dS t) → dcF U g φ = A.exS a t • φ
def EigK (φ : DA Δ → V) (a : Chs F) : Prop := ∀ t g, A.DomS (dS t) → A.IsElD g (dS t) → dcF A.dat.U2 g φ = A.exS a t • φ
structure GOps (B : Base (U3 Δ) (GA Δ) V) (s : B.Tw) (u : ParN F 3 → Module.End ℂ B.Forms) (Θ : Module.End ℂ B.Forms) : Prop where
  eq : ∀ d g, A.DomS d → A.IsElG g d → ∀ φ : B.Forms, (u d φ).1 = dcF A.dat.UG g φ.1
  mul : ∀ d d', A.DomS d → A.DomS d' → u (d * d') = u d * u d'
  lev : ∀ d, (∀ v ∈ A.Sg, ∀ i, d v i ∈ (A.V v).H) → u d = 1
  th : ∀ d, A.DomS d → Θ * u d = u (sg d) * Θ
  tr : ∀ t, A.Cone t → s.R (A.dat.FG t) = ∑ y ∈ A.Ys, u (A.dG t y) * Θ
end SD
structure GlobIn : Prop where
  tf : TFId0
  bG : BaseG
  bS : BaseS
  bK : BaseK
  fG : FinG
  fS : FinS
  fK : FinK
def SpecF : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Δ : F) (A : SD Δ), A.Ok →
    ∀ (VG VS VK : Type) [AddCommGroup VG] [Module ℂ VG] [FiniteDimensional ℂ VG] [AddCommGroup VS] [Module ℂ VS]
      [FiniteDimensional ℂ VS] [AddCommGroup VK] [Module ℂ VK] [FiniteDimensional ℂ VK] (ch : F → ℂ)
      (BG : Base (U3 Δ) (GA Δ) VG) (s : BG.Tw) (x : DA Δ) (BS : Base (SU Δ) (SA Δ) VS) (BK : Base (DX Δ) (DA Δ) VK),
    A.dat.IsBG ch BG s → A.dat.Off x → A.dat.IsBS ch x BS → A.dat.IsBK ch BK →
    ∀ (a : Chs F) (φ : SA Δ → VS), φ ∈ BS.Forms → φ ≠ 0 → A.EigS BS.U φ a →
    (∃ φ' ∈ BG.Forms, φ' ≠ 0 ∧ A.EigG φ' a) ∨ ∃ φ' ∈ BK.Forms, φ' ≠ 0 ∧ A.EigK φ' (a ^ 2)
end UpperTheory.V.Z.Sym.So
end


