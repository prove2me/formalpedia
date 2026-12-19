-- Prove2me | Definitions.hex_04.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_DegreeHermitianFormula
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_DegreeHermitianFormula
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:00:21.724045+00:00
-- url     : https://prove2.me/theorems/04cf960a-a537-55be-9c3a-615230856f78
-- title:
--   Degree Hermitian Formula
-- statement:
--   Definitions and structural lemmas for Degree Hermitian Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/DegreeHermitianFormula.lean

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
namespace UpperTheory.V.Lit.Geo
def OneStep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))) (Ξ : AlgRep E a)
    (Y : GA E a → Herm E a) (C : ℝ), IsFld U Y C → ∀ q : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ η : Co Ξ q, IsLev U Ξ η →
      ∃ η' : Co Ξ q, IsLev U Ξ η' ∧ dCo (smLie Ξ) η' = dCo (smLie Ξ) η ∧ ∀ (g : GA E a) (M M' : ℝ), 0 ≤ M → 0 ≤ M' →
        (∀ h : GL (Fin a) (Cinf E), h.val * star h.val = 1 + (Y g).1 → Bd η (g * infGL E a h) M) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ h : GL (Fin a) (Cinf E), h.val * star h.val = 1 + t • (Y g).1 →
          Bd (Ξ := Ξ) (dCo (smLie Ξ) η) (g * infGL E a h) M') → Bd η' g (B * (M + M'))
def BdBasis : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (q : ℕ),
    ∃ (T : Finset (Fin q → Herm E a)) (B : ℝ), 0 ≤ B ∧ ∀ (α : Co Ξ q) (g : GA E a) (M : ℝ), 0 ≤ M →
      (∀ X ∈ T, ‖ev (α X) (GroundTheory.Automorphic.CuspidalSpectrum.retractOne g : KernelIndexFullLattice.G1 E a).1‖ ≤ M) → Bd α g (B * M)
def BdCompact : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))),
    IsOpen (U : Set (GL (Fin a) (Af E))) → ∀ (Ξ : AlgRep E a) (q : ℕ) (α : Co Ξ q), IsLev U Ξ α → ∀ R : ℝ,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ g : GA E a, qht g ≤ R → Bd α g M
def BdGrowth : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (q : ℕ) (α : Co Ξ q),
    (Moderate α → ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : GA E a, Bd α g (C * qht g ^ N)) ∧
    (Rapid α → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : GA E a, Bd α g (C / qht g ^ N))
def Prim : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))),
    IsOpen (U : Set (GL (Fin a) (Af E))) → ∀ (Ξ : AlgRep E a) (f : GA E a → ℝ) (Y : GA E a → Herm E a) (C c f₀ : ℝ),
    IsStep U f Y C c f₀ → ∀ (q : ℕ) (η : Co Ξ q), IsLev U Ξ η → Moderate (Ξ := Ξ) (dCo (smLie Ξ) η) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∃ η' : Co Ξ q, IsLev U Ξ η' ∧ dCo (smLie Ξ) η' = dCo (smLie Ξ) η ∧
        ∀ g : GA E a, f g ≤ n * c → Bd η' g (Real.exp (D * (n + 1)))
def CutBd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (q : ℕ) (u : Sm E a) (η ζ : Co Ξ q),
    (∀ (X : Fin (q + 1) → Herm E a) g, ev (dCo (smLie Ξ) ζ X) g = u.1 g • ev (dCo (smLie Ξ) η X) g +
      ∑ i : Fin (q + 1), ((-1 : ℂ) ^ (i : ℕ) * (lie E a (toL (X i).1) u).1 g) • ev (η (i.removeNth X)) g) →
    ∀ (g : GA E a) (s b M M' : ℝ), 0 ≤ M → 0 ≤ M' → 0 ≤ b →
      ‖1 - u.1 (GroundTheory.Automorphic.CuspidalSpectrum.retractOne g : KernelIndexFullLattice.G1 E a).1‖ ≤ s →
      (∀ X, ‖(lie E a X u).1 (GroundTheory.Automorphic.CuspidalSpectrum.retractOne g : KernelIndexFullLattice.G1 E a).1‖ ≤ b * ‖X‖) →
      (b = 0 ∨ Bd η g M) → Bd (Ξ := Ξ) (dCo (smLie Ξ) η) g M' →
      Bd (Ξ := Ξ) (dCo (smLie Ξ) η - dCo (smLie Ξ) ζ) g (s * M' + (q + 1) * b * M)
def Approx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ U : Subgroup (GL (Fin a) (Af E)),
    IsOpen (U : Set (GL (Fin a) (Af E))) → IsCompact (U : Set (GL (Fin a) (Af E))) → ∀ (Ξ : AlgRep E a) (q : ℕ) (η : Co Ξ q),
    IsLev U Ξ η → Moderate (Ξ := Ξ) (dCo (smLie Ξ) η) → ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ R : ℝ, ∃ ζ : Co Ξ q, IsLev U Ξ ζ ∧
      CSupp ζ ∧ CSupp (Ξ := Ξ) (dCo (smLie Ξ) ζ) ∧ ∀ g : GA E a,
        (qht g ≤ R → Bd (Ξ := Ξ) (dCo (smLie Ξ) η - dCo (smLie Ξ) ζ) g 0) ∧
        Bd (Ξ := Ξ) (dCo (smLie Ξ) η - dCo (smLie Ξ) ζ) g (C * qht g ^ N)
def PtRetr : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (U : Subgroup (GL (Fin a) (Af E))),
    IsOpen (U : Set (GL (Fin a) (Af E))) → ∀ (Ξ : AlgRep E a) (r : ℝ) (χ : HChar E) (G : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ) (n : ℕ) (e : Fin n → Herm E a),
    IsData Ξ r χ G e → ∀ (q : ℕ) (α β : Co Ξ q), IsLev U Ξ α → IsLev U Ξ β → ∀ g : GA E a,
      ptIp χ G e α β g = ∑ I : Fin q → Fin n,
        star (ev (α fun i => e (I i)) (GroundTheory.Automorphic.CuspidalSpectrum.retractOne g : KernelIndexFullLattice.G1 E a).1) ⬝ᵥ
          G *ᵥ ev (β fun i => e (I i)) (GroundTheory.Automorphic.CuspidalSpectrum.retractOne g : KernelIndexFullLattice.G1 E a).1
def PtBd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (U : Subgroup (GL (Fin a) (Af E))),
    IsOpen (U : Set (GL (Fin a) (Af E))) → ∀ (Ξ : AlgRep E a) (r : ℝ) (χ : HChar E) (G : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ) (n : ℕ) (e : Fin n → Herm E a),
    IsData Ξ r χ G e → ∀ q : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ α β : Co Ξ q, IsLev U Ξ α → IsLev U Ξ β → ∀ (g : GA E a) (M M' : ℝ),
      0 ≤ M → 0 ≤ M' → Bd α g M → Bd β g M' → ‖ptIp χ G e α β g‖ ≤ B * M * M'
end UpperTheory.V.Lit.Geo


