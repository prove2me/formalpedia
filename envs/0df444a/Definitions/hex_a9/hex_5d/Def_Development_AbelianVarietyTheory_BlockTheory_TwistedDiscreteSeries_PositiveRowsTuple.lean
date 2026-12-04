-- Prove2me | Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:02.245315+00:00
-- url     : https://prove2.me/theorems/a95dd49b-176a-5c57-aff7-5a54dbc9f25c
-- title:
--   Positive Rows Tuple
-- statement:
--   Definitions and structural lemmas for Positive Rows Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PositiveRowsTuple.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain Polynomial
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
namespace GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
attribute [local instance] Formalism.BasicNotions.Host.cmStar
local instance factPrime (D : D7) (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
section
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
abbrev PlOver (k : Fin 2) : Type := {PP : R.Pg // R.C.P.Div k PP.1}
abbrev Labels (D : D7) : Type := ∀ k : Fin 2, GlobalTheory.GLq.LabelDatum (D.host.g k)
abbrev ResIso : Type := ∀ (k : Fin 2) (PP : PlOver R k), ZMod (D.host.g k) ≃+* kP PP.1.1
abbrev TameLab : Type := ∀ k : Fin 2, PlOver R k → Fin D.R.m → (ZMod (D.host.g k))ˣ
abbrev Tuple : Type := ∀ k : Fin 2, PlOver R k → GlobalTheory.GLq.Gn (D.host.g k) D.R.r → ℂ
def IsTameLab (Lb : Labels D) (iso : ResIso R) (c : TameLab R) : Prop :=
  ∀ (k : Fin 2) (PP : PlOver R k) (j : Fin D.R.m) (u : (ZMod (D.host.g k))ˣ) (u' : (kP PP.1.1)ˣ),
    (u' : kP PP.1.1) = iso k PP (u : ZMod (D.host.g k)) →
      ((R.chi ((j : ℕ) + 1) PP.1.1 u' : ℂˣ) : ℂ) =
        GlobalTheory.GLq.thetaOf (Lb k) 1
          (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) (c k PP j : ZMod (D.host.g k)))
          (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) (u : ZMod (D.host.g k)))
def IsGoodTuple (Lb : Labels D) (c : TameLab R) (τ : Tuple R) : Prop :=
  ∀ k : Fin 2, ∃ f : PlOver R k → (ZMod (D.host.g k))[X],
    (∀ PP, GlobalTheory.GLq.IsIrr (τ k PP) ∧ GlobalTheory.GLq.HasLabel (Lb k) (τ k PP) (f PP)) ∧
      Formalism.CyclotomicNorms.IsGood D.R.r (D.host.g k) f (c k) ∧ Formalism.CyclotomicNorms.IsGood D.R.r (D.host.g k) f fun PP j => (c k PP j)⁻¹
def IsCharOf (iso : ResIso R) (χ : G → D.what₂.LL) (τ : Tuple R) : Prop :=
  ∀ g : G, D.what₂.embLL (χ g) = ∏ k : Fin 2, ∏ᶠ PP : PlOver R k,
    τ k PP (Formalism.UG.bc ((iso k PP).symm : kP PP.1.1 →+* ZMod (D.host.g k)) (R.eG g PP.1))
def GoodTypes : Prop :=
  ∃ (Lb : Labels D) (iso : ResIso R) (c : TameLab R), IsTameLab R Lb iso c ∧
    (∀ χ ∈ A.X, ∃ τ, IsGoodTuple R Lb c τ ∧ IsCharOf R iso χ τ) ∧
    ∀ τ, IsGoodTuple R Lb c τ → ∃ χ ∈ A.X, IsCharOf R iso χ τ
def V0C : Submodule ℂ (R.HX A.μ0).H :=
  Submodule.span ℂ (R.jX A.μ0 '' ((A.fam.R A.μ0).goodF A.X : Set (A.fam.amb.FR A.μ0)))
def UC : Submodule ℂ (R.HX A.μ0).H := V0C R ⊓ LinearMap.ker (R.Th A.μ0)
def KerRational : Prop :=
  Submodule.span ℂ (R.jX A.μ0 '' {x | R.jX A.μ0 x ∈ UC R}) = UC R
def dimRows (b : Bool) : ℕ := Module.finrank ℂ ((R.EEat (R.levR F b)).comap R.HE.e)
def dimQ (b : Bool) : ℕ := (lv (F.fc (R.toCx F).zs) b).dQ A.μ0
def HidaSetting : Prop :=
  R.toLevCh.Is A.μ0 ∧ R.IsGrp F ∧ R.IsFam ∧ R.IsModels ∧ R.IsChain ∧ R.IsThP ∧ R.IsScal F ∧ GoodTypes R
end
def AtScale (eps x0 : ℝ) (D : D7) : Prop :=
  ∃ L : SizeData₂ D, L.sc.eps = eps ∧ x0 ≤ L.sc.x ∧ Nonempty (ParameterChoice' D L) ∧ Formalism.MainNotions.SizesAt L
def AtLargeScale (P : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL], RealDat D A Ks → Face D A → Prop) : Prop :=
  ∀ eps : ℝ, ∃ x0 : ℝ, ∀ D : D7, AtScale eps x0 D →
    ∀ (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
      (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
      HidaSetting R F → P D G Pl0 T A Ks R F
def RowsPos : Prop := AtLargeScale fun _ _ _ _ _ _ _ _ _ _ _ R F => ∀ b, 0 < dimRows R F b
def DimQEq : Prop := AtLargeScale fun _ _ _ _ _ _ _ _ _ _ _ R F => KerRational R → ∀ b, dimQ R F b = dimRows R F b
def QPos : Prop :=
  AtLargeScale fun _ _ _ _ _ _ _ _ _ _ _ R F => KerRational R → ∀ b, (lv (F.fc (R.toCx F).zs) b).Pos
end GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
end


