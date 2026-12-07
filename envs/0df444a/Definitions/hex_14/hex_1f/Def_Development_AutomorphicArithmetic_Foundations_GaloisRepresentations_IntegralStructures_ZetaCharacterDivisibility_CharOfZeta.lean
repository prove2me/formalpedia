-- Prove2me | Definitions.hex_14.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_CharOfZeta
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_CharOfZeta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:12:29.944029+00:00
-- url     : https://prove2.me/theorems/141f2d2b-b91e-57cb-a7b3-12fd331711ac
-- title:
--   Char Of Zeta
-- statement:
--   Definitions and structural lemmas for Char Of Zeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/CharOfZeta.lean

import Mathlib
import Definitions.hex_61.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PhiOfDivOf
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.Int.Div
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
abbrev cj : Ideles E →* Ideles E := Units.map (conjAd E).toMonoidHom
def quo : Ideles E →* Ideles E := (MonoidHom.id (Ideles E)) / cj E
def IsZeta (a : ℕ) (ζ : Ideles E →* UA E a) : Prop :=
  ∀ z, ((ζ z : UA E a) : GA E a) = Matrix.GeneralLinearGroup.scalar (Fin a) (quo E z)
def ZetaEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ), ∃ ζ : Ideles E →* UA E a, IsZeta E a ζ ∧ Continuous ζ ∧
    (∀ z x, ζ z * x = x * ζ z) ∧ (∀ k : Eˣ, ζ (diagUnits E k) ∈ ratU E a) ∧ ∀ z, cj E z = z → ζ z = 1
def ZetaLoc : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ) (ζ : Ideles E →* UA E a), IsZeta E a ζ →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ∀ u : (w.adicCompletion E)ˣ,
      ζ (localIdele E w u) ∈ locU a w ∧ cLoc w (ζ (localIdele E w u)) = Matrix.GeneralLinearGroup.scalar (Fin a) u
def SchurU : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ) (U : Submodule ℂ (UA E a → ℂ)), IsAutRepU U →
    ∀ z : UA E a, (∀ x, z * x = x * z) → ∃ c : ℂ, ∀ φ ∈ U, RU E a z φ = c • φ
def CharOfZeta : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ) (U : Submodule ℂ (UA E a → ℂ)), IsAutRepU U →
    ∀ ζ : Ideles E →* UA E a, Continuous ζ → (∀ z x, ζ z * x = x * ζ z) → (∀ k : Eˣ, ζ (diagUnits E k) ∈ ratU E a) →
    (∀ z, ∃ c : ℂ, ∀ φ ∈ U, RU E a (ζ z) φ = c • φ) →
    ∃ χ : HChar E, ∀ z, ∀ φ ∈ U, RU E a (ζ z) φ = ((χ.1 z : ℂˣ) : ℂ) • φ
def AlgOfFix : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (χ : HChar E), (∀ z, cj E z = z → χ.1 z = 1) →
    ∃ n : (E →+* ℂ) → ℤ, IsAlgPos χ n
def SatCent : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (w : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin a) (w.adicCompletion E)))
    (B : Multiset ℂˣ), GlobalTheory.LFun.HasSatGL w σ.ρ B → ∃ x : σ.V, x ≠ 0 ∧
      (∀ u : (w.adicCompletion E)ˣ, IsUnitAt w u → σ.ρ (Matrix.GeneralLinearGroup.scalar (Fin a) u) x = x) ∧
      ∀ u : (w.adicCompletion E)ˣ, IsUnifAt w u →
        σ.ρ (Matrix.GeneralLinearGroup.scalar (Fin a) u) x = ((B.prod : ℂˣ) : ℂ) • x
end UpperTheory.Gal.Int.Div
end


