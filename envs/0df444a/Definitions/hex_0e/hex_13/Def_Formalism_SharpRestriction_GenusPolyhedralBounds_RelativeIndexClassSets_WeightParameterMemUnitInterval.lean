-- Prove2me | Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:11:02.850087+00:00
-- url     : https://prove2.me/theorems/0e139e08-2d4c-48cc-882f-89ea338b7bfa
-- title:
--   Weight Parameter Mem Unit Interval
-- statement:
--   Definitions and structural lemmas for Weight Parameter Mem Unit Interval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Theorems.hex_06.hex_d8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isDVR_OO
import Theorems.hex_78.hex_e6.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isLatIn_cut
import Theorems.hex_e2.hex_a8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_localization_iff_mem_span
import Theorems.hex_fd.hex_f1.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_sc_inv
import Theorems.hex_35.hex_06.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_anti_right
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
structure Run (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) where

  jn : ℕ

  X : WeightAlgebra.PJ D B P jn

  S : WeightAlgebra.Scal B

  ka : WeightFamilies.Wt D jn

  wL : WeightFamilies.Wt D jn

  wF : WeightFamilies.Wt D jn

  T : ℕ

  nus : HeightOneSpectrum (𝓞 B.KO) → ℝ

  β : ℝ
namespace Run
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} (Q : Run D B P)
def Concl : Prop := WeightAlgebra.Concl Q.X Q.S Q.ka Q.wL Q.wF Q.T Q.nus Q.β
def M0 : Submodule (𝓞 B.KO) (B.Cusp Q.jn Q.ka) := B.Mlat Q.jn Q.ka
def Th0 : Submodule (𝓞 B.KO) (B.Cusp Q.jn Q.ka) :=
  (Q.X.Theta Q.S Q.ka Q.wL Q.wF Q.T).comap ((Q.X.inc Q.ka).restrictScalars (𝓞 B.KO))
def eLa (la : HeightOneSpectrum (𝓞 B.KO)) : ℤ := Q.X.eLa Q.T Q.nus la
end Run
section Comparison₂
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def RemOK {n : ℕ} (v : HeightOneSpectrum (𝓞 K)) (M Th : Submodule (𝓞 K) (Fin n → K)) (E : ℕ) (ρ : ℝ) : Prop :=
  ∀ W : Submodule K (Fin n → K), (lix v (cut W M) (cut W Th) : ℝ) ≤ (E : ℝ) * (finrank K W : ℝ) + ρ
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
def rOf (O : OnObj S P' c) (k : Bool) (v : HeightOneSpectrum (𝓞 K)) (j : Bs.J) : ℝ :=
  if k then O.r2 v j else O.r1 v j
def used (O : OnObj S P' c) (v : HeightOneSpectrum (𝓞 K)) : Bool := decide (plc v = O.pde)
structure TheoremZeroData (O : OnObj S P' c) {D : D7} (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) [Algebra B.KO K] where

  run : Bool → Bs.J → Run D B P

  ι : ∀ k j, B.Cusp (run k j).jn (run k j).ka →ₗ[B.KO] (Fin (O.nZ j) → K)

  ThR : Bool → HeightOneSpectrum (𝓞 K) → ∀ j, Submodule (𝓞 K) (Fin (O.nZ j) → K)

  e0 : Bool → HeightOneSpectrum (𝓞 B.KO) → Bs.J → ℤ

  ER : Bool → HeightOneSpectrum (𝓞 K) → Bs.J → ℕ

  indep : ∀ k j (m : ℕ) (b : Fin m → B.Cusp (run k j).jn (run k j).ka),
    LinearIndependent B.KO b → LinearIndependent K fun a => ι k j (b a)

  isLattice_lattice : ∀ k j, Submodule.IsLattice B.KO (run k j).M0

  Ms_eq : ∀ k j, O.Ms j = Submodule.span (𝓞 K) (ι k j '' ((run k j).M0 : Set _))

  Ms_top : ∀ j, Submodule.span K (O.Ms j : Set (Fin (O.nZ j) → K)) = ⊤

  Th_le : ∀ k v j, Submodule.span (𝓞 K) (ι k j '' ((run k j).Th0 : Set _)) ≤ ThR k v j

  exponent_bound_ter : ∀ k la j, ((run k j).T : ℝ) * (run k j).nus la ≤ (e0 k la j : ℝ)

  E_le : ∀ k v j, (v.asIdeal.ramificationIdx (𝓞 B.KO) : ℤ) * e0 k (v.under (𝓞 B.KO)) j ≤ (ER k v j : ℤ)

  Th1_eq : ∀ v j, O.Th1 v j = ThR (used O v) v j

  E_used : ∀ v j, O.E v j = ER (used O v) v j

  Th1_ok : AtPair S fun v => ∀ j, (O.Th1 v j).FG ∧ O.Th1 v j ≤ O.Th v j

  a_ok : ∀ v j, O.a v j ≠ 0 ∧ vw v (O.a v j) = (O.E v j : ℤ)

  r_nonneg : ∀ k v j, 0 ≤ rOf O k v j

  r_le : ∀ k v j (ρ : ℝ), 0 ≤ ρ → RemOK v (O.Ms j) (ThR k v j) (ER k v j) ρ → rOf O k v j ≤ ρ

  r_ok : ∀ v j (ρ : ℝ), 0 ≤ ρ → RemOK v (O.Ms j) (O.Th1 v j) (O.E v j) ρ →
    RemOK v (O.Ms j) (O.Th1 v j) (O.E v j) (O.r v j)

  weight_parameter_mem_unit_interval : 0 ≤ O.de2 ∧ O.de2 ≤ 1

  budget : ∀ k j, (run k j).β ≤ (O.nZ j : ℝ) * (O.f * O.m * O.b * O.de2)
end Comparison₂
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen)
section Comp
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
def bcC : F →ₗ[K] TensorProduct K (v.adicCompletion K) F := TensorProduct.mk K (v.adicCompletion K) F 1
def locC (N : Submodule R F) : Submodule (v.adicCompletionIntegers K) (TensorProduct K (v.adicCompletion K) F) :=
  Submodule.span (v.adicCompletionIntegers K) (bcC v '' (N : Set F))
def locKC (W : Submodule K F) : Submodule (v.adicCompletion K) (TensorProduct K (v.adicCompletion K) F) :=
  Submodule.span (v.adicCompletion K) (bcC v '' (W : Set F))
def LengthLocalizationLeCompletion : Prop :=
  ∀ (A T : Submodule R F) (W : Submodule K F),
    Module.length (v.adicCompletionIntegers K)
      (↥(locC v A ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K)) ⧸
        (locC v T ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K)).comap
          (locC v A ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K)).subtype) ≠ ⊤ →
    Module.length R (↥(localization₂ v.asIdeal (A ⊓ W.restrictScalars R)) ⧸
        (localization₂ v.asIdeal (A ⊓ W.restrictScalars R ⊓ T)).comap (localization₂ v.asIdeal (A ⊓ W.restrictScalars R)).subtype) ≤
    Module.length (v.adicCompletionIntegers K)
      (↥(locC v A ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K)) ⧸
        (locC v T ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K)).comap
          (locC v A ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K)).subtype)
def CompletionPreservesFinrank : Prop :=
  ∀ W : Submodule K F, FiniteDimensional K W → finrank (v.adicCompletion K) (locKC v W) = finrank K W
def CompletionSpanContainment : Prop :=
  ∀ (A : Submodule R F) (W : Submodule K F), W ≤ Submodule.span K (A : Set F) →
    locKC v W ≤ Submodule.span (v.adicCompletion K) (bcC v '' (A : Set F))
end Comp
section BC
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
def up (ι : Z0 →ₗ[K0] (Fin n → K)) (A0 : Submodule (𝓞 K0) Z0) : Submodule (𝓞 K) (Fin n → K) :=
  Submodule.span (𝓞 K) (ι '' (A0 : Set Z0))
def IndexMulRamificationIndex (ι : Z0 →ₗ[K0] (Fin n → K)) : Prop :=
  (∀ (m : ℕ) (b : Fin m → Z0), LinearIndependent K0 b → LinearIndependent K fun a => ι (b a)) →
  Submodule.span K (Set.range ι) = ⊤ →
  ∀ A0 C0 : Submodule (𝓞 K0) Z0, A0.FG → Submodule.span K0 (A0 : Set Z0) = ⊤ → C0.FG →
    Submodule.span K0 (C0 : Set Z0) = ⊤ → ∀ v : HeightOneSpectrum (𝓞 K),
    lidx v.asIdeal (up ι A0) (up ι C0) =
      (v.asIdeal.ramificationIdx (𝓞 K0) : ℤ) * lidx (v.under (𝓞 K0)).asIdeal A0 C0
def ValuationMulRamificationIndex (K0 K : Type) [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K] : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K)) (a : K0), a ≠ 0 →
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap K0 K a)) =
      (v.asIdeal.ramificationIdx (𝓞 K0) : ℤ) *
        FractionalIdeal.count K0 (v.under (𝓞 K0)) (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K0)) a)
def RamificationIndexNeZero (K0 K : Type) [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal.ramificationIdx (𝓞 K0) ≠ 0
def SumOverPlacesLeBaseSum (K0 K : Type) [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K] : Prop :=
  ∀ r : HeightOneSpectrum (𝓞 K0) → ℝ, (∀ la, 0 ≤ r la) → Summable (fun la => r la * Formalism.BasicNotions.lw K0 la) →
    ∀ S' : Finset (HeightOneSpectrum (𝓞 K)),
      ∑ v ∈ S', Formalism.BasicNotions.lw K v * ((v.asIdeal.ramificationIdx (𝓞 K0) : ℝ) * r (v.under (𝓞 K0))) ≤
        ∑' la, r la * Formalism.BasicNotions.lw K0 la
end BC
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
section CompP
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
abbrev OOv : Subalgebra R K :=
  Localization.subalgebra.ofField K v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors
end CompP
section CompD
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
end CompD
section CompA
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
end CompA
section CompM
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
end CompM
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
section Comp
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
end Comp
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (OO isDVR_OO mem_localization_iff_mem_span)
section LocBasis
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {Z : Type} [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z] [FiniteDimensional K Z]
end LocBasis
section StructureSheafH2BaseChange
open Formalism.HermitianLatticesTheory
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
end StructureSheafH2BaseChange
section Main
open Formalism.HermitianLatticesTheory
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
end Main
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
section BC4
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
end BC4
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling
def lenC {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R) (A T : Submodule R F)
    (V : Submodule (v.adicCompletion K) (TensorProduct K (v.adicCompletion K) F)) : ℕ∞ :=
  Module.length (v.adicCompletionIntegers K)
      (↥(locC v A ⊓ V.restrictScalars (v.adicCompletionIntegers K)) ⧸
        (locC v T ⊓ V.restrictScalars (v.adicCompletionIntegers K)).comap
          (locC v A ⊓ V.restrictScalars (v.adicCompletionIntegers K)).subtype)
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling Formalism.DivisionValues
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (mem_sc_inv isLatIn_cut qlen_anti_right)
section Mono
variable {R K V : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
end Mono
section BC5
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [StarRing K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
end BC5
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
section Rem
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
def rem (v : HeightOneSpectrum (𝓞 K)) (M Th : Submodule (𝓞 K) (Fin n → K)) (E : ℕ) : ℝ :=
  max 0 (sSup (Set.range fun W : Submodule K (Fin n → K) =>
    (lix v (cut W M) (cut W Th) : ℝ) - (E : ℝ) * (finrank K W : ℝ)))
end Rem
section Exp
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
def EOf (e0 : HeightOneSpectrum (𝓞 K0) → ℤ) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  ((v.asIdeal.ramificationIdx (𝓞 K0) : ℤ) * e0 (v.under (𝓞 K0))).toNat
end Exp
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end
section
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
  {O : OnObj S P' c} {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} [Algebra B.KO K]
end Formalism.MainNotions.Gaps.LocalGlobalPassage
end
end


