-- Prove2me | Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:49:05.448216+00:00
-- url     : https://prove2.me/theorems/165e9b5b-8745-5fba-abc7-1dafa45fc6fa
-- title:
--   Gluing Mass Of Gluing Facts
-- statement:
--   Definitions and structural lemmas for Gluing Mass Of Gluing Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean

import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Dat
variable (D : D7)
abbrev SumWLine : Type := (D.sp.X 0).V × D.host.E
def embedWithZ {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) : SumWLine D →ₗ[D.host.E] (VS D).V :=
  (D.sp.iXY 0).coprod (LinearMap.toSpanSingleton D.host.E (VS D).V F0.z)
def latticeWithZ {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LatV D) : Submodule (𝓞 D.host.E) (SumWLine D) :=
  (Lsub Λ (lf D F0)).comap ((embedWithZ D F0).restrictScalars (𝓞 D.host.E))
def extendByOne (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) : SumWLine D ≃ₗ[D.host.E] SumWLine D :=
  γ.prodCongr (LinearEquiv.refl D.host.E D.host.E)
def intersectFirstSummand (𝓛 : Submodule (𝓞 D.host.E) (SumWLine D)) : Submodule (𝓞 D.host.E) (D.sp.X 0).V :=
  𝓛.comap ((LinearMap.inl D.host.E (D.sp.X 0).V D.host.E).restrictScalars (𝓞 D.host.E))
theorem extendByOne_one : extendByOne D 1 = 1 := by
  apply LinearEquiv.ext
  rintro ⟨w, c⟩
  rfl
theorem extendByOne_mul (a b : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) :
    extendByOne D (a * b) = extendByOne D a * extendByOne D b := by
  apply LinearEquiv.ext
  rintro ⟨w, c⟩
  rfl
@[instance_reducible] def unitaryActOnLatticesWLine : MulAction (isom (D.sp.X 0).hT) (Submodule (𝓞 D.host.E) (SumWLine D)) where
  smul γ 𝓛 := gmap (extendByOne D γ.1) 𝓛
  one_smul 𝓛 := by
    change gmap (extendByOne D 1) 𝓛 = 𝓛
    rw [extendByOne_one, gmap_one]
  mul_smul a b 𝓛 := by
    change gmap (extendByOne D (a.1 * b.1)) 𝓛 = gmap (extendByOne D a.1) (gmap (extendByOne D b.1) 𝓛)
    rw [extendByOne_mul, gmap_mul]
@[instance_reducible] def unitaryActOnLatticesW : MulAction (isom (D.sp.X 0).hT) (Submodule (𝓞 D.host.E) (D.sp.X 0).V) where
  smul γ M := gmap γ.1 M
  one_smul M := gmap_one M
  mul_smul a b M := gmap_mul a.1 b.1 M
end Dat
section Glue
open Classical
def ForPrimeFlag (D : D7) (u : D.what₂.Word)
    (Q : (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) → Prop) : Prop :=
  (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) →
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → Q F0
def LatticeClassesIff (D : D7) (u : D.what₂.Word) : Prop :=
  ForPrimeFlag D u fun F0 => ∀ Λ₁ Λ₂ : LatV D, IsRowLat D F0 Λ₁ → IsRowLat D F0 Λ₂ →
    ((∃ σ ∈ stabF D F0, gmap σ Λ₁ = Λ₂) ↔
      ∃ γ ∈ isom (D.sp.X 0).hT, gmap (extendByOne D γ) (latticeWithZ D F0 Λ₁) = latticeWithZ D F0 Λ₂)
def CardAutEqCardIsometryStabilizer (D : D7) (u : D.what₂.Word) : Prop :=
  ForPrimeFlag D u fun F0 => ∀ Λ : LatV D, IsRowLat D F0 Λ →
    Nat.card (autLz D F0 Λ) =
      Nat.card {γ : isom (D.sp.X 0).hT // gmap (extendByOne D γ.1) (latticeWithZ D F0 Λ) = latticeWithZ D F0 Λ}
def IsometriesTransportLattices (D : D7) (u : D.what₂.Word) : Prop :=
  ForPrimeFlag D u fun F0 => ∀ γ ∈ isom (D.sp.X 0).hT, ∀ Λ₁ : LatV D, IsRowLat D F0 Λ₁ →
    ∃ Λ₂ : LatV D, IsRowLat D F0 Λ₂ ∧ latticeWithZ D F0 Λ₂ = gmap (extendByOne D γ) (latticeWithZ D F0 Λ₁)
def GluingCount (D : D7) (u : D.what₂.Word) : Prop :=
  ForPrimeFlagLattice D u fun F0 Λ => ∀ M ∈ genus (D.sp.X 0).hT (L0X D Λ (lf D F0)),
    {𝓛 | 𝓛 ∈ {𝓛 | ∃ Λ', IsRowLat D F0 Λ' ∧ latticeWithZ D F0 Λ' = 𝓛} ∧ intersectFirstSummand D 𝓛 = M}.Finite ∧
    {𝓛 | 𝓛 ∈ {𝓛 | ∃ Λ', IsRowLat D F0 Λ' ∧ latticeWithZ D F0 Λ' = 𝓛} ∧ intersectFirstSummand D 𝓛 = M}.ncard = (Tu D u - 1) ^ D.R.f
def OrthLatticesOneGenus (D : D7) (u : D.what₂.Word) : Prop :=
  ForPrimeFlagLattice D u fun F0 Λ => ∀ Λ' : LatV D, IsRowLat D F0 Λ' →
    L0X D Λ' (lf D F0) ∈ genus (D.sp.X 0).hT (L0X D Λ (lf D F0))
end Glue
end Formalism.MainNotions.BridgeLemma₂
end


