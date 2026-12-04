-- Prove2me | Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:11:25.692997+00:00
-- url     : https://prove2.me/theorems/6943f226-4f4c-503d-9c44-a4969d4cfa55
-- title:
--   Loc Model
-- statement:
--   Definitions and structural lemmas for Loc Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Theorems.hex_7e.hex_11.Thm_Formalism_FourierDecayAlt_P_A5x7_datum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_4c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_datum_of_OK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.LocModel.LM.DeltaA
open ValuativeRel
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] K]
  [Algebra ℤ_[ℓ] K] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K]
end Formalism.L2.SG.Pf.LocModel.LM.DeltaA
namespace Formalism.L2.SG.Pf.LocModel.LM.DeltaB
open Polynomial
variable {R K A : Type} [CommRing R] [Field K] [CommRing A] [Algebra R K] [Algebra K A] [Algebra R A]
  [IsScalarTower R K A]
end Formalism.L2.SG.Pf.LocModel.LM.DeltaB
namespace Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DeltaUnitCof : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ᶠ p in Filter.cofinite, δ p ∈ 𝒪[(D.s.atP p).Fp] ∧ (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]
def IotaIntCof : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (x : D.host.E), ∀ᶠ p in Filter.cofinite, (D.s.atP p).ιE x ∈ (D.s.atP p).O
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM.DeltaC
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}
end Formalism.L2.SG.Pf.LocModel.LM.DeltaC
namespace Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DiffTrivCof : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ᶠ p in Filter.cofinite, ∀ z : (D.s.atP p).Ep,
      (∀ y ∈ (D.s.atP p).O, (D.s.atP p).psiE (z * y) = 1) → z ∈ (D.s.atP p).O
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def EpDualCof : Prop :=
  ∀ D : Formalism.BasicNotions.D7, ∀ᶠ p in Filter.cofinite, ∀ z : (D.s.atP p).Ep,
    (∀ y ∈ (D.s.atP p).O, Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep (z * y) ∈ 𝒪[(D.s.atP p).Fp]) →
      z ∈ (D.s.atP p).O
def FpUnifCof : Prop :=
  ∀ D : Formalism.BasicNotions.D7, ∀ᶠ p in Filter.cofinite, ∀ x : (D.s.atP p).Fp, x ∉ 𝒪[(D.s.atP p).Fp] →
    (((Loc.resChar p : ℕ) : (D.s.atP p).Fp) * x)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]
def FpDegCof : Prop :=
  ∀ D : Formalism.BasicNotions.D7, ∀ᶠ p in Filter.cofinite,
    haveI := (D.s.atP p).ellPrime
    ¬ (Loc.resChar p ∣ Module.finrank ℚ_[Loc.resChar p] (D.s.atP p).Fp)
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
end Formalism.L2.SG.Pf.LocModel.LM
namespace Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.LocModel
namespace Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section PtUnit
variable {D : Formalism.BasicNotions.D7}
def UnitIn {B : Type} [CommRing B] (O : Subring B) (x : B) : Prop := x ∈ O ∧ ∃ y ∈ O, x * y = 1
end PtUnit
end Formalism.L2.SG.Pf.LocModel
namespace Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section PtUnit2
variable {D : Formalism.BasicNotions.D7}
def PtUnitAEBody (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (T T' n : ℕ) (w : Point D.host.E n), n ≤ D.R.rS + 1 →
    {p : PlF D | ¬ ((M p).split = none ∧ (∀ x ∈ (M p).R, (M p).psiR x = 1) ∧
      ∃ a, modPt δ T T' p w = some a ∧ (M p).InGLR a)}.Finite
end PtUnit2
end Formalism.L2.SG.Pf.LocModel
namespace Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
section Triv
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E]
def oneMat (M : Loc.Model F E) (m : ℕ) : M.Mat (m + 1) :=
  ⟨1, by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]; exact isUnit_one⟩
def trivCls (M : Loc.Model F E) (m : ℕ) : M.Cls m := Quotient.mk (M.isoSetoid m) (oneMat M m)
end Triv
section Top
variable {D : Formalism.BasicNotions.D7}
def thTriv (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) : ∀ p, Option ((M p).Cls D.R.rS) :=
  fun p => some (trivCls (M p) D.R.rS)
def TopUnramBody (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ T T' : ℕ, ∃ θ0 : ∀ p, Option ((M p).Cls D.R.rS),
      ∀ w : Point D.host.E (D.R.rS + 1), (∃ S : Finset (PlF D), UnramOff M δ T T' θ0 S w) ∧
        ∀ p, BBsq M δ T T' p w
end Top
end Formalism.L2.SG.Pf.LocModel
namespace Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
section Alp
variable {D : Formalism.BasicNotions.D7}
def qPl (p : PlF D) : ℝ := (Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) : ℝ)
def AlpBoundBody (D : Formalism.BasicNotions.D7) : Prop :=
  2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k → ∀ (u u' : D.what₂.Word) (p : PlF D),
    Real.exp (-(2 * (qPl p ^ (D.R.k - 2 * D.R.rS - 2))⁻¹)) ≤ Formalism.L2.SG.DataInst.alpD u u' p ∧
      Formalism.L2.SG.DataInst.alpD u u' p ≤ Real.exp (2 * (qPl p ^ (D.R.k - 2 * D.R.rS - 2))⁻¹)
end Alp
end Formalism.L2.SG.Pf.LocModel
namespace Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical
section LMK
variable {D : Formalism.BasicNotions.D7}
def placeOf (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hOK : ∀ p, (M p).OK) (p : PlF D) :
    PB.Place D.host.E where
  K := (D.s.atP p).Ep
  tr := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK (M p) (hOK p)
  R := (M p).R
  ψ := (M p).psiR
  datum := Formalism.MainNotions.LocalModelPeriodLattices.datum_of_OK (M p) (hOK p)
  char0 := fun n hn => by
    haveI := (D.s.atP p).char0
    have h : ((n : (D.s.atP p).Fp)) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [← map_natCast (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep) n]
    exact (IsUnit.mk0 _ h).map _
  σ := (D.s.atP p).ιE
def ePt (K : Type) [CommRing K] : A5.Point K := ([], fun _ => 1)
def mpt (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' i : ℕ) (p : PlF D) (x : TB.Pt D.host.E) :
    Option (Loc.Pt (D.s.atP p).Ep i) :=
  (ptOfList i x).bind (fun w => modPt δ T T' p w)
def etaL (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' i : ℕ) (p : PlF D) (x : TB.Pt D.host.E) :
    A5.Point (D.s.atP p).Ep :=
  match mpt δ T T' i p x with
  | some a => Formalism.MainNotions.LocalModelPeriodLattices.tr a
  | none => ePt _
def dL (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' i : ℕ) (p : PlF D) (x : TB.Pt D.host.E) : ℂ :=
  match mpt δ T T' i p x with
  | some _ => 1
  | none => 0
def dT (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' : ℕ)
    (p : PlF D) (x : TB.Pt D.host.E) : ℂ :=
  match ptOfList (D.R.rS + 1) x with
  | some w => (match modPt δ T T' p w with
    | some _ => dfac M δ T T' p w
    | none => 0)
  | none => 0
def clT (x : TB.Pt D.host.E) : Option D.host.E :=
  match ptOfList (D.R.rS + 1) x with
  | some w => kind w
  | none => none
def aL (i : ℕ) (x : TB.Pt D.host.E) : ℝ :=
  match ptOfList i x with
  | some _ => (phi i x)⁻¹
  | none => 0
end LMK
end Formalism.L2.SG.Pf.LocModel
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.DataCut
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
open Classical
end Formalism.L2.SG.Pf


