-- Prove2me | Definitions.hex_5b.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:24:49.210731+00:00
-- url     : https://prove2.me/theorems/5b944c92-c5ad-5870-88b1-2b5b5d3f12a1
-- title:
--   PExpb St
-- statement:
--   Definitions and structural lemmas for PExpb St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/PExpbSt.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.BCT ValuativeRel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Tail.BS
def hkS {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
    (f : G → ℂ) (v : V) : V :=
  ∑ᶠ q : G ⧸ K, f q.out • ρ q.out v
def SplitT : Prop :=
  ∀ (G H V W : Type) [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W) (K : Subgroup G) (L : Subgroup H)
    (X Y : Type) (f : X → G → ℂ) (g : Y → H → ℂ) (α : X → ℂ) (β : Y → ℂ) (v : V ⊗[ℂ] W),
    Nonempty X → Nonempty Y → (∀ x, α x ≠ 0) → (∀ y, β y ≠ 0) →
    (∀ x, {q : G ⧸ K | f x q.out ≠ 0}.Finite) → (∀ y, {q : H ⧸ L | g y q.out ≠ 0}.Finite) →
    (∀ x a k, k ∈ K → f x (a * k) = f x a) → (∀ y b l, l ∈ L → g y (b * l) = g y b) →
    v ∈ fixed (extTensor ρ σ) (K.prod L) → v ≠ 0 →
    (∀ x y, hkS (extTensor ρ σ) (K.prod L) (fun m => f x m.1 * g y m.2) v = (α x * β y) • v) →
    (∃ u ∈ fixed ρ K, u ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, hkS ρ K (f x) u = (c * α x) • u) ∧
    (∃ u ∈ fixed σ L, u ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ y, hkS σ L (g y) u = (c * β y) • u)
def DcosFin : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (t : GLw n w),
    {q : GLw n w ⧸ iwGL n w | dcos n w t q.out ≠ 0}.Finite ∧
      ∀ a k, k ∈ iwGL n w → dcos n w t (a * k) = dcos n w t a
def SubqEig : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
    IsSmooth ρ → HasFiniteLength ρ → ∀ (K : Subgroup G) (X : Type) (f : X → G → ℂ) (γ : X → ℂ) (u : V),
    u ∈ fixed ρ K → u ≠ 0 → (∀ x, {q : G ⧸ K | f x q.out ≠ 0}.Finite) → (∀ x, hkS ρ K (f x) u = γ x • u) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ G W), IsSmooth τ ∧ τ.IsIrreducible ∧
      IsSubquotient τ ρ ∧ ∃ u' ∈ fixed τ K, u' ≠ 0 ∧ ∀ x, hkS τ K (f x) u' = γ x • u'
def JacHk : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π →
    ∀ (ϖ : kˣ), ord k ϖ = 1 → ∀ x : Fin n → ℤ, StrictAnti x → ∀ u ∈ fixed π (iwahori k (Fin n)),
      (Submodule.Quotient.mk (hkS π (iwahori k (Fin n))
          (fun g => if ∃ a ∈ iwahori k (Fin n), ∃ b ∈ iwahori k (Fin n),
            g = a * diagT k (Fin n) (fun i => ϖ ^ x i) * b then (1 : ℂ) else 0) u) :
        Jacquet π (unipB k (Fin n))) =
      ((Nat.card 𝓀[k] : ℂ) ^ (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * x i)) •
        jacBU π (fun i => ϖ ^ x i) (Submodule.Quotient.mk u)
def JacEig : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GLw n w) V), IsSmooth π →
    ∀ (ϖ : (w.adicCompletion E)ˣ), ordL (ϖ : w.adicCompletion E) = 1 → ∀ (ξ : Fin n → ℂˣ) (c : ℂ) (x : Fin n → ℤ),
    StrictAnti x → ∀ u ∈ fixed π (iwGL n w),
      hkS π (iwGL n w) (dcos n w (tdiag ϖ x)) u =
        (c * (qh w ^ (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * x i) * pw ξ x)) • u →
      jacB π (fun i => ϖ ^ x i) (Submodule.Quotient.mk u) =
        (c * pw ξ x) • (Submodule.Quotient.mk u : Jacquet π (unipB (w.adicCompletion E) (Fin n)))
def JacquetIwahoriTorusFixed : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    ∀ u ∈ fixed π (iwahori k (Fin n)), ∀ t ∈ torusO k (Fin n),
      jacB π t (Submodule.Quotient.mk u) = (Submodule.Quotient.mk u : Jacquet π (unipB k (Fin n)))
def ExtChar : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (M : Type) [AddCommGroup M] [Module ℂ M] (R : Representation ℂ (Fin n → kˣ) M) (z : M) (ϖ : kˣ)
    (ξ : Fin n → ℂˣ) (c : ℂ), z ≠ 0 → ord k ϖ = 1 → (∀ t ∈ torusO k (Fin n), R t z = z) →
    (∀ x : Fin n → ℤ, StrictAnti x → R (fun i => ϖ ^ x i) z = (c * pw ξ x) • z) →
    ∀ t, R t z = (torusChar (fun i => unrChar k (ξ i)) t : ℂ) • z
def JacFG : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → π.IsIrreducible →
    ∃ Z : Finset (Jacquet π (unipB k (Fin n))), Submodule.span ℂ {m | ∃ t, ∃ z ∈ Z, m = jacB π t z} = ⊤
def QuotChar : Prop :=
  ∀ (A : Type) [CommGroup A] (M : Type) [AddCommGroup M] [Module ℂ M] (R : Representation ℂ A M) (Z : Finset M),
    Submodule.span ℂ {m | ∃ a, ∃ z ∈ Z, m = R a z} = ⊤ → ∀ (χ : A →* ℂˣ) (z : M), z ≠ 0 →
    (∀ a, R a z = (χ a : ℂ) • z) → ∃ ℓ : M →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ a m, ℓ (R a m) = (χ a : ℂ) * ℓ m
end PositivityTheory.Rg.BcB.F.Tail.BS
end


