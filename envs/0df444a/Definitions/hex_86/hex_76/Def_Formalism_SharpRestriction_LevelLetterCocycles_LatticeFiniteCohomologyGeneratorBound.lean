-- Prove2me | Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:59.509548+00:00
-- url     : https://prove2.me/theorems/8676fa5a-287c-563f-912a-a7b5f86524c8
-- title:
--   Lattice Finite Cohomology Generator Bound
-- statement:
--   Definitions and structural lemmas for Lattice Finite Cohomology Generator Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section PID
variable {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {Q : Type} [AddCommGroup Q] [Module O Q]
variable {M : Type} [AddCommGroup M] [Module O M]
end PID
section Core
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def KerChain (PD : PeriodData G Qp K₀ K B BdR) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {FF : Type} [AddCommGroup FF] [Module O FF] (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L)) (n m : ℕ) (c : ℝ)
    (e : ℕ) : Prop :=
  ∃ (k : ℕ) (Fl : ℕ → Submodule O FF) (gen : Finset ℕ),
    gen.card ≤ 4 * n ∧ k - gen.card ≤ 3 * n / 2 ∧ Fl 0 = ⊤ ∧ gen ⊆ Finset.range k ∧
    (∀ i < k, Fl (i + 1) ≤ Fl i ∧
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module O Q) (ob : ↥(Fl i) →ₗ[O] Q),
        (∀ x : ↥(Fl i), ob x = 0 ↔ (x : FF) ∈ Fl (i + 1)) ∧
        (i ∈ gen → ∃ s : Finset Q, s.card ≤ m ∧ Submodule.span O (↑s : Set Q) = ⊤) ∧
        (i ∉ gen → ∃ L kO : ℕ, Module.length O Q ≤ (L : ℕ∞) ∧ lenOl PD (O := O) = kO ∧
          (L : ℝ) ≤ c * kO)) ∧
    ∀ x ∈ Fl k, ((PD.p : O) ^ e) • (g x : G → T₂.V) ∈ F.ImF PD
def LatticeFiniteCohomologyGeneratorBound [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m →
      ∃ s : Finset (LatticeCohomology T₂.L), Submodule.span O (↑s : Set (LatticeCohomology T₂.L)) = latticeFiniteCohomology PD T₂.L ∧
        s.card ≤ (n + 1) * finrank LL T₂.V
def ExpC (l h η S e₀ : ℕ) : Prop :=
  ∃ (a b : ℕ) (s₁ E e₂ : ℝ), b ≤ h ∧ (a : ℝ) ≤ aR l (h + η) + 1 ∧
    s₁ ≤ (2 * (a : ℝ) + 2 * (η : ℝ) + (S : ℝ)) / ((l : ℝ) - 1) + 2 * lam l (h + η) ∧
    E ≤ (3 * (a : ℝ) + (S : ℝ) + 2 * (η : ℝ)) / ((l : ℝ) - 1) + 3 * lam l (h + η) ∧
    e₂ ≤ (b : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) + E + 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η)
      + 2 * (S : ℝ) + 5 + lam l (h + η) ∧
    (e₀ : ℝ) ≤ s₁ + 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig l h η + e₂ + (S : ℝ) + E + Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η)
def LocalLiftingConditions [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m →
      ∃ e₀ : ℕ, ExpC PD.p (hpar n b S) η S e₀ ∧
        (∀ (FF : Type) [AddCommGroup FF] [Module O FF] [Module.Free O FF] [Module.Finite O FF]
          (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L)),
          (∀ z : ↥(latticeFiniteCocycles PD T₂.L), ∃ x : FF, (z : G → T₂.V) - (g x : G → T₂.V) ∈ latticeCoboundaries T₂.L) →
          KerChain PD F g n m ((finrank LL T₂.V : ℝ) * (S : ℝ) +
            2 * (m : ℝ) * cD PD.p (hpar n b S + η)) e₀) ∧
        (m = 0 → F.LiftF PD (e₀ + 3 * S))
end Core
def localLiftingConditionsGlobal (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], LocalLiftingConditions ((HW l).W K 1 LL hg)
end Formalism.MainNotions.RamifiedCoefficientChains


