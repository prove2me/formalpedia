-- Prove2me | Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:31.238152+00:00
-- url     : https://prove2.me/theorems/136b80e4-0edc-5e2e-b152-d5136bd9fa7c
-- title:
--   Dz Match Cut
-- statement:
--   Definitions and structural lemmas for Dz Match Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzMatchCut.lean

import Mathlib
import Definitions.hex_fe.hex_b6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTypeCut
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
def gs {g : ℕ} (ψ₀ : AddChar (ZMod g) Circle) {K : Type} [Field K] [Algebra (ZMod g) K] (η : Kˣ →* ℂˣ) : ℂ :=
  ∑ᶠ z : Kˣ, (η z : ℂ) * (ψ₀ (Algebra.trace (ZMod g) K (z : K)) : ℂ)
def nmChar {g : ℕ} (K : Type) [Field K] [Algebra (ZMod g) K] (χ : (ZMod g)ˣ →* ℂˣ) : Kˣ →* ℂˣ :=
  χ.comp (Units.map (Algebra.norm (ZMod g) : K →* ZMod g))
def IsGamma {g n : ℕ} [Fact g.Prime] (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g n)) (γ : ℂ) : Prop :=
  ∀ v : τ, ∑ᶠ y : Gn g n, (ψ₀ (Matrix.trace (y : Mt g n)) : ℂ) • τ.ρ y⁻¹ v = γ • v
def IsLower {g m : ℕ} (b : Gn g m) : Prop := ∀ i j : Fin m, i < j → (b : Mt g m) i j = 0
def IsCell {g m : ℕ} [Fact g.Prime] (ψ₀ : AddChar (ZMod g) Circle) (W : Gn g m → ℂ) : Prop :=
  (∀ u ∈ unipB (ZMod g) (Fin m), ∀ x, W (u * x) = ((ψ₀ (superDiag u))⁻¹ : Circle) * W x) ∧
    (∀ b, IsLower b → ∀ x, W (x * b) = W x) ∧ W 1 ≠ 0
def FinEq {g m : ℕ} [Fact g.Prime] (τ : FDRep ℂ (Gn g (m + 1))) (l : Module.Dual ℂ τ) (W : Gn g m → ℂ) (s : ℂ) : Prop :=
  ∀ v : τ, ∑ᶠ x : Gn g m, l (τ.ρ (tilde (corner x)) v) * W (tilde x) = s * ∑ᶠ x : Gn g m, l (τ.ρ (corner x) v) * W x
def Lifts1 {g : ℕ} [Fact g.Prime] {k : Type} [Field k] (i : ℚ_[g] ≃+* k) (ψ₀ : AddChar (ZMod g) Circle)
    (ψ : AddChar k Circle) : Prop := ∀ x : ℤ_[g], ψ (i (x : ℚ_[g])) = ψ₀ (PadicInt.toZMod x)
def LiftsChar {g : ℕ} [Fact g.Prime] {k : Type} [Field k] (i : ℚ_[g] ≃+* k) (χ₀ : (ZMod g)ˣ →* ℂˣ)
    (χ : kˣ →* ℂˣ) : Prop :=
  (∀ (u : ℤ_[g]ˣ) (x : kˣ), (x : k) = i ((u : ℤ_[g]) : ℚ_[g]) →
    χ x = χ₀ (Units.map (PadicInt.toZMod (p := g)).toMonoidHom u)) ∧ ∀ x : kˣ, (x : k) = (g : k) → χ x = 1
def HasCellVec {g m : ℕ} [Fact g.Prime] {k : Type} [Field k] (i : ℚ_[g] ≃+* k) (ψ : AddChar k Circle)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin m) k) V) : Prop :=
  ∃ (l : Module.Dual ℂ V) (v : V), IsFunctional ψ⁻¹ ρ l ∧ l v ≠ 0 ∧
    ∀ x : GL (Fin m) ℤ_[g], IsLower (GlobalTheory.GLp.red g m x) →
      ρ (Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g m x)) v = v
def NarrowBig : Prop :=
  ∀ (E E' Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field E'] [NumberField E'] [Field Ω] [Algebra E E'] [Algebra E Ω]
    [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w')
    (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc →
    ∀ (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ n : ℕ, 0 < n → (n = 1 ∨ 16 * n ^ 2 < g) → ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2 → normV w' = g ^ n →
    ∀ a' : Weil h' →* (w'.adicCompletion E')ˣ, IsLocalArtin h' a' →
    ∀ (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K), Function.Surjective red →
      RingHom.ker red = w'.asIdeal →
    ∀ θ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n θ →
    ∀ τ : FDRep ℂ (Gn g n), IsCusp τ.character →
      (∀ y : Gn g n, Irreducible (y : Mt g n).charpoly → ∀ z : Kˣ, aeval (z : K) (y : Mt g n).charpoly = 0 →
        τ.character y = (-1) ^ (n - 1) * ∑ j ∈ Finset.range n, ((θ (z ^ g ^ j) : ℂˣ) : ℂ)) →
    ∀ σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (w.adicCompletion E)),
      GlobalTheory.SerSys.TameGen.Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ →
      ∀ (t : Ine (F := E') A) (x : 𝓞 E') (z : Kˣ), red x = z →
        Valued.v ((a' (ineIncl h' t) : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x : E')) < 1 →
        (rc (cls σ)).inePol (AlgEquiv.restrictScalars E (t : G E' Ω)) =
          ∏ j ∈ Finset.range n, (X - C ((θ (z ^ g ^ j) : ℂˣ) : ℂ))
def LMatchBig : Prop :=
  ∀ (E E' Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field E'] [NumberField E'] [Field Ω] [Algebra E E'] [Algebra E Ω]
    [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w')
    (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc →
    ∀ (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ n : ℕ, 0 < n → (n = 1 ∨ 16 * n ^ 2 < g) → ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2 → normV w' = g ^ n →
    ∀ a' : Weil h' →* (w'.adicCompletion E')ˣ, IsLocalArtin h' a' →
    ∀ (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K), Function.Surjective red →
      RingHom.ker red = w'.asIdeal →
    ∀ θ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n θ →
    ∀ τ : FDRep ℂ (Gn g n), IsCusp τ.character →
      (∀ y : Gn g n, Irreducible (y : Mt g n).charpoly → ∀ z : Kˣ, aeval (z : K) (y : Mt g n).charpoly = 0 →
        τ.character y = (-1) ^ (n - 1) * ∑ j ∈ Finset.range n, ((θ (z ^ g ^ j) : ℂˣ) : ℂ)) →
    ∀ σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (w.adicCompletion E)),
      GlobalTheory.SerSys.TameGen.Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ →
    ∀ ξ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n ξ →
      (∀ (t : Ine (F := E') A) (x : 𝓞 E') (z : Kˣ), red x = z →
        Valued.v ((a' (ineIncl h' t) : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x : E')) < 1 →
        (rc (cls σ)).inePol (AlgEquiv.restrictScalars E (t : G E' Ω)) =
          ∏ j ∈ Finset.range n, (X - C ((ξ (z ^ g ^ j) : ℂˣ) : ℂ))) →
      ∃ k : ℕ, ∀ z : Kˣ, ξ z = θ (z ^ g ^ k)
def LOne : Prop :=
  ∀ (E E' Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field E'] [NumberField E'] [Field Ω] [Algebra E E'] [Algebra E Ω]
    [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w')
    (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc →
    ∀ (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ n : ℕ, 0 < n → n = 1 → ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2 → normV w' = g ^ n →
    ∀ a' : Weil h' →* (w'.adicCompletion E')ˣ, IsLocalArtin h' a' →
    ∀ (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K), Function.Surjective red →
      RingHom.ker red = w'.asIdeal →
    ∀ θ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n θ →
    ∀ τ : FDRep ℂ (Gn g n), IsCusp τ.character →
      (∀ y : Gn g n, Irreducible (y : Mt g n).charpoly → ∀ z : Kˣ, aeval (z : K) (y : Mt g n).charpoly = 0 →
        τ.character y = (-1) ^ (n - 1) * ∑ j ∈ Finset.range n, ((θ (z ^ g ^ j) : ℂˣ) : ℂ)) →
    ∀ σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (w.adicCompletion E)),
      GlobalTheory.SerSys.TameGen.Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ →
    ∀ ξ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n ξ →
      (∀ (t : Ine (F := E') A) (x : 𝓞 E') (z : Kˣ), red x = z →
        Valued.v ((a' (ineIncl h' t) : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x : E')) < 1 →
        (rc (cls σ)).inePol (AlgEquiv.restrictScalars E (t : G E' Ω)) =
          ∏ j ∈ Finset.range n, (X - C ((ξ (z ^ g ^ j) : ℂˣ) : ℂ))) →
      ∃ k : ℕ, ∀ z : Kˣ, ξ z = θ (z ^ g ^ k)
def LPin : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (n : ℕ), 2 ≤ n → 16 * n ^ 2 < g →
    ∀ (K : Type) [Field K] [Algebra (ZMod g) K], Nat.card K = g ^ n →
    ∀ ψ₀ : AddChar (ZMod g) Circle, ψ₀ ≠ 1 → ∀ θ ξ : Kˣ →* ℂˣ,
      GlobalTheory.Published.IsRegularChar g n θ → GlobalTheory.Published.IsRegularChar g n ξ →
      (∀ χ₀ : (ZMod g)ˣ →* ℂˣ, ∃ r : ℕ, 0 < r ∧
        (gs ψ₀ (θ * nmChar K χ₀)⁻¹ * gs ψ₀ ξ⁻¹) ^ r = (gs ψ₀ (ξ * nmChar K χ₀)⁻¹ * gs ψ₀ θ⁻¹) ^ r) →
      ∃ k : ℕ, ∀ z : Kˣ, ξ z = θ (z ^ g ^ k)
def LKondo : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (n : ℕ), 2 ≤ n → 16 * n ^ 2 < g →
    ∀ (K : Type) [Field K] [Algebra (ZMod g) K], Nat.card K = g ^ n →
    ∀ ψ₀ : AddChar (ZMod g) Circle, ψ₀ ≠ 1 → ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ θ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n θ → ∀ τ : FDRep ℂ (Gn g n), IsCusp τ.character →
      (∀ y : Gn g n, Irreducible (y : Mt g n).charpoly → ∀ z : Kˣ, aeval (z : K) (y : Mt g n).charpoly = 0 →
        τ.character y = (-1) ^ (n - 1) * ∑ j ∈ Finset.range n, ((θ (z ^ g ^ j) : ℂˣ) : ℂ)) →
      IsGamma ψ₀ τ (κ * gs ψ₀ θ⁻¹)
def LFE : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (m : ℕ) (ψ₀ : AddChar (ZMod g) Circle), ψ₀ ≠ 1 →
    ∀ τ : FDRep ℂ (Gn g (m + 1)), IsCusp τ.character → ∀ γ : ℂ, IsGamma ψ₀ τ γ →
    ∀ l : Module.Dual ℂ τ, IsFunctional ψ₀ τ.ρ l →
    ∀ x : τ, (∀ b : Gn g m, IsLower b → τ.ρ (corner b) x = x) →
      (g : ℂ) ^ (m * (m + 1) ^ 2 / 2) * l (τ.ρ (longElt (m + 1) (ZMod g) * corner (longElt m (ZMod g))) x) =
        γ ^ m * l x
def FinPair : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (m : ℕ) (ψ₀ : AddChar (ZMod g) Circle), ψ₀ ≠ 1 →
    ∀ τ : FDRep ℂ (Gn g (m + 1)), IsCusp τ.character → ∀ γ : ℂ, IsGamma ψ₀ τ γ →
    ∀ l : Module.Dual ℂ τ, IsFunctional ψ₀ τ.ρ l → l ≠ 0 → ∀ W : Gn g m → ℂ, IsCell ψ₀ W →
    ∀ s : ℂ, FinEq τ l W s → (g : ℂ) ^ (m * (m + 1) ^ 2 / 2) * s = γ ^ m
def LFinPair : Prop := LFE → FinPair
def LPsi : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (g : ℕ) [Fact g.Prime]
    (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ ψ₀ : AddChar (ZMod g) Circle, ψ₀ ≠ 1 →
      ∃ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ ∧ ψ ≠ 1 ∧ Lifts1 i ψ₀ ψ
def GenSph : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (g : ℕ) [Fact g.Prime]
    (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ ψ₀ : AddChar (ZMod g) Circle, ψ₀ ≠ 1 → ∀ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ → Lifts1 i ψ₀ ψ →
    ∀ m : ℕ, ∃ (τ₀ : IrrRep (GL (Fin m) (w.adicCompletion E))) (ω : (w.adicCompletion E)ˣ →* ℂˣ),
      IsSpherical (cls τ₀).rep ∧ HasCentralChar τ₀.ρ ω ∧ HasCellVec i ψ τ₀.ρ
def LGen : Prop := GlobalTheory.Published.BernsteinUnitaryProductIrreducible → GenSph
def Red : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (g : ℕ) [Fact g.Prime]
    (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ ψ₀ : AddChar (ZMod g) Circle, ψ₀ ≠ 1 → ∀ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ → Lifts1 i ψ₀ ψ →
    ∀ (m : ℕ) (τ : FDRep ℂ (Gn g (m + 1))), IsCusp τ.character →
    ∀ σ : IrrRep (GL (Fin (m + 1)) (w.adicCompletion E)), IsCuspidal σ.ρ →
      GlobalTheory.SerSys.TameGen.Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ →
    ∀ (τ₀ : IrrRep (GL (Fin m) (w.adicCompletion E))) (ω : (w.adicCompletion E)ˣ →* ℂˣ),
      HasCentralChar τ₀.ρ ω → HasCellVec i ψ τ₀.ρ → ∀ e : ℂ, HasPairEps ψ σ.ρ τ₀.ρ e →
      ∃ (l : Module.Dual ℂ τ) (W : Gn g m → ℂ), IsFunctional ψ₀ τ.ρ l ∧ l ≠ 0 ∧ IsCell ψ₀ W ∧
        FinEq τ l W ((ω (-1) : ℂ) ^ m * e)
def LRed : Prop := DiscreteGroups.sglob.LConv.CuspGen → Red
def LTw : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (g : ℕ) [Fact g.Prime]
    (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ (n : ℕ) (K : Type) [Field K] [Algebra (ZMod g) K], Nat.card K = g ^ n → 0 < n →
    ∀ χ₀ : (ZMod g)ˣ →* ℂˣ, ∃ (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hχ : IsSmoothChar χ), LiftsChar i χ₀ χ ∧
    ∀ θ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n θ → ∀ τ : FDRep ℂ (Gn g n), IsCusp τ.character →
      (∀ y : Gn g n, Irreducible (y : Mt g n).charpoly → ∀ z : Kˣ, aeval (z : K) (y : Mt g n).charpoly = 0 →
        τ.character y = (-1) ^ (n - 1) * ∑ j ∈ Finset.range n, ((θ (z ^ g ^ j) : ℂˣ) : ℂ)) →
    ∀ σ : IrrRep (GL (Fin n) (w.adicCompletion E)),
      GlobalTheory.SerSys.TameGen.Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ →
      ∃ (τ' : FDRep ℂ (Gn g n)) (σ' : IrrRep (GL (Fin n) (w.adicCompletion E))),
        GlobalTheory.Published.IsRegularChar g n (θ * nmChar K χ₀) ∧ IsCusp τ'.character ∧
        (∀ y : Gn g n, Irreducible (y : Mt g n).charpoly → ∀ z : Kˣ, aeval (z : K) (y : Mt g n).charpoly = 0 →
        τ'.character y = (-1) ^ (n - 1) * ∑ j ∈ Finset.range n, (((θ * nmChar K χ₀) (z ^ g ^ j) : ℂˣ) : ℂ)) ∧
        GlobalTheory.SerSys.TameGen.Inflates (σ'.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ' ∧
        cls σ' = (cls σ).tw χ hχ
def TameRec : Prop :=
  ∀ (M Ω : Type) [Field M] [NumberField M] [IsTotallyComplex M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 M)) (h : IsPlaceOver A v),
    ((g : ℕ) : 𝓞 M) ∈ v.asIdeal → ((g : ℕ) : 𝓞 M) ∉ v.asIdeal ^ 2 →
    ∀ a : Weil h →* (v.adicCompletion M)ˣ, IsLocalArtin h a →
    ∀ π : Ω, π ^ (normV v - 1) = (g : Ω) → ∀ (t : Ine (F := M) A) (x : 𝓞 M),
      Valued.v ((a (ineIncl h t) : v.adicCompletion M) - algebraMap M (v.adicCompletion M) (x : M)) < 1 →
      A.valuation ((t : G M Ω) π / π - algebraMap M Ω (x : M)) < 1
def LTameRec : Prop := GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.ChevalleyUnits → TameRec
def GalEps : Prop :=
  ∀ (E E' Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field E'] [NumberField E'] [Field Ω] [Algebra E E'] [Algebra E Ω]
    [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w')
    (i : ℚ_[g] ≃+* w.adicCompletion E), Continuous i →
    ∀ n : ℕ, 2 ≤ n → ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2 → normV w' = g ^ n →
    ∀ a' : Weil h' →* (w'.adicCompletion E')ˣ, IsLocalArtin h' a' →
    ∀ (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K), Function.Surjective red →
      RingHom.ker red = w'.asIdeal →
    ∀ (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a) (ε : EpsFamily A), IsDeligneEps ε →
    ∀ ψ₀ : AddChar (ZMod g) Circle, ψ₀ ≠ 1 → ∀ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ → ψ ≠ 1 →
    ∀ y : WD h, IsIrrWD y → IsTameWD y → y.lpDim = n →
    ∀ ξ : Kˣ →* ℂˣ, GlobalTheory.Published.IsRegularChar g n ξ →
      (∀ (t : Ine (F := E') A) (x : 𝓞 E') (z : Kˣ), red x = z →
        Valued.v ((a' (ineIncl h' t) : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x : E')) < 1 →
        y.inePol (AlgEquiv.restrictScalars E (t : G E' Ω)) =
          ∏ j ∈ Finset.range n, (X - C ((ξ (z ^ g ^ j) : ℂˣ) : ℂ))) →
    ∀ u : WD h, u.unr →
    ∀ (χ₀ : (ZMod g)ˣ →* ℂˣ) (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hχ : IsSmoothChar χ), LiftsChar i χ₀ χ →
      ∃ r : ℕ, 0 < r ∧
        ((ε E w h ψ ((y.lpTwist (χ.comp a) (ha.smooth hχ)).lpChar u) : ℂ) * gs ψ₀ ξ⁻¹ ^ u.lpDim) ^ r =
          ((ε E w h ψ (y.lpChar u) : ℂ) * gs ψ₀ (ξ * nmChar K χ₀)⁻¹ ^ u.lpDim) ^ r
def LGal : Prop := GlobalTheory.Published.LocalLanglandsGL → TameRec → GalEps
def LOneOf : Prop := TameRec → LOne
end DiscreteGroups.sglob.DzType


