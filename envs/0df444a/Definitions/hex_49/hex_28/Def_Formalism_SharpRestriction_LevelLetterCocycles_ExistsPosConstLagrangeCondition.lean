-- Prove2me | Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:56.501057+00:00
-- url     : https://prove2.me/theorems/4928cef5-3fd9-4629-baec-1b31a3f3fd41
-- title:
--   Exists Pos Const Lagrange Condition
-- statement:
--   Definitions and structural lemmas for Exists Pos Const Lagrange Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section Lagrange
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] (v : AddValuation LL (WithTop ℚ))
end Lagrange
section MassData
variable {O : Type} [CommRing O] [IsDomain O]
variable [IsPrincipalIdealRing O] {M : Type} [AddCommGroup M] [Module O M] [Module.Free O M]
  [Module.Finite O M]
end MassData
section Core
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def preIm (PD : PeriodData G Qp K₀ K B BdR) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {FF : Type} [AddCommGroup FF] [Module O FF] (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L)) : Submodule O FF :=
  ((F.ImF PD).comap (latticeFiniteCocycles PD T₂.L).subtype).comap g
def MassData (PD : PeriodData G Qp K₀ K B BdR) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (n r m : ℕ) (c : ℝ) (e : ℕ) : Prop :=
  ∃ (FF : Type) (_ : AddCommGroup FF) (_ : Module O FF) (_ : Module.Free O FF)
    (_ : Module.Finite O FF) (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L)) (k : ℕ) (Fl : ℕ → Submodule O FF)
    (gen : Finset ℕ),
    (∀ z : ↥(latticeFiniteCocycles PD T₂.L), ∃ x : FF, (z : G → T₂.V) - (g x : G → T₂.V) ∈ latticeCoboundaries T₂.L) ∧
    Module.finrank O FF ≤ (n + 1) * r ∧ gen.card ≤ 4 * n ∧ k - gen.card ≤ 3 * n / 2 ∧
    Fl 0 = ⊤ ∧ (∀ i < k, Fl (i + 1) ≤ Fl i) ∧ gen ⊆ Finset.range k ∧
    (∀ i ∈ gen, ∃ s : Finset FF, s.card ≤ m ∧ (↑s : Set FF) ⊆ Fl i ∧
      Fl i ≤ Submodule.span O (↑s : Set FF) ⊔ Fl (i + 1)) ∧
    (∀ i < k, i ∉ gen → ∃ L kO : ℕ,
      Module.length O (↥(Fl i) ⧸ (Fl (i + 1) ⊔ preIm PD F g).comap (Fl i).subtype) ≤ (L : ℕ∞) ∧
        lenOl PD (O := O) = kO ∧ (L : ℝ) ≤ c * kO) ∧
    ∀ x ∈ Fl k, ((PD.p : O) ^ e) • (g x : G → T₂.V) ∈ F.ImF PD
def OpenC [NeZero n] (W : LocWach PD LL O v n) (R : ℕ → Prop) (C : ℝ) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → R m →
      ∃ e : ℕ, (e : ℝ) ≤ eBd 32 4 10 C PD.p (hpar n b S + η) S η ∧
        MassData PD F n (Module.finrank LL T₂.V) m
          ((Module.finrank LL T₂.V : ℝ) * (S : ℝ) + 2 * (m : ℝ) * cD PD.p (hpar n b S + η)) e ∧
        (m = 0 → F.LiftF PD (e + 3 * S))
end Core
def openKR (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (R : ℕ → Prop) (C : ℝ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], OpenC ((HW l).W K 1 LL hg) R C
end Formalism.MainNotions.RamifiedCoefficientChains


