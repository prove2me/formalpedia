-- Prove2me | Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:38.618791+00:00
-- url     : https://prove2.me/theorems/37c7695c-6e62-567a-bd3d-70ca1ea24a1b
-- title:
--   Unif VSpec
-- statement:
--   Definitions and structural lemmas for Unif VSpec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/UnifVSpec.lean

import Mathlib
import Definitions.hex_f3.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensAAOf
import Definitions.hex_6f.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHC
import Definitions.hex_ed.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExistsUnifFv
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
def unifV {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : Fv F v :=
  ((v.valuation_exists_uniformizer F).choose : Fv F v)
def lamF {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
    (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (a M : ℕ) (n : ℕ) :
    AddSubgroup (Fin a → Fin M → Fv F v ⊗[F] E) :=
  smulSub (unifV v ^ (n + 1)) (latSub b v a M)
def hF {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
    (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (a : ℕ)
    (n : ℕ) : AddSubgroup (HermR (Fv F v) σ a) :=
  smulSub (unifV v ^ (n + 1)) (hermO b v σ a)
def LatFacts : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E →ₐ[F] E) (d : ℕ) (b : Module.Basis (Fin d) F E) (a M : ℕ)
    (v : HeightOneSpectrum (𝓞 F)),
    (∀ n, IsOpen (lamF b v a M n : Set (Fin a → Fin M → Fv F v ⊗[F] E))) ∧
    (∀ n, IsCompact (lamF b v a M n : Set (Fin a → Fin M → Fv F v ⊗[F] E))) ∧
    Antitone (lamF b v a M) ∧ lamF b v a M 0 ≤ latSub b v a M ∧
    (∀ n, IsOpen (hF b v σ a n : Set (HermR (Fv F v) σ a))) ∧
    (∀ n, IsCompact (hF b v σ a n : Set (HermR (Fv F v) σ a))) ∧
    (∀ N' ∈ 𝓝 (0 : HermR (Fv F v) σ a), ∃ n, (hF b v σ a n : Set (HermR (Fv F v) σ a)) ⊆ N')
def HensAA : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J), SWa1 F E σ M J → Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility F E σ M J →
    ∀ (a : ℕ), 1 ≤ a → 2 * a < M → ∀ (X0 : Fin a → Fin M → E)
    (hT : ∀ i j, σ (gramE σ J X0 j i) = gramE σ J X0 i j), (gramE σ J X0).det ≠ 0 →
    ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ᶠ v in cofinite,
    ∀ y ∈ latSub b v a M, gramH (Fv F v) σ (sigma_invol σ hCM.2.2.2) J hJ.1 y - hermOf (Fv F v) σ (gramE σ J X0) hT ∈ hF b v σ a 0 →
      ∃ D : (Fin a → Fin M → Fv F v ⊗[F] E) →+ HermR (Fv F v) σ a,
        (∀ n, (lamF b v a M n).map D = hF b v σ a n) ∧ ∀ n, ∀ Z ∈ lamF b v a M 0,
          ∀ W ∈ lamF b v a M n, gramH (Fv F v) σ (sigma_invol σ hCM.2.2.2) J hJ.1 (y + Z + W) - gramH (Fv F v) σ (sigma_invol σ hCM.2.2.2) J hJ.1 (y + Z) - D W ∈ hF b v σ a (n + 1)
def IdxAA : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J), SWa1 F E σ M J → Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility F E σ M J →
    ∀ (a : ℕ), 1 ≤ a → 2 * a < M → ∀ (X0 : Fin a → Fin M → E)
    (hT : ∀ i j, σ (gramE σ J X0 j i) = gramE σ J X0 i j), (gramE σ J X0).det ≠ 0 →
    ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ᶠ v in cofinite,
    ∀ (μ : Measure (Fin a → Fin M → Fv F v ⊗[F] E)) (ν : Measure (HermR (Fv F v) σ a)), μ.IsAddHaarMeasure →
      ν.IsAddHaarMeasure →
      μ (latV b v) = (Nat.card (𝓞 F ⧸ v.asIdeal) : ENNReal) ^ (2 * M * a) * μ (lamF b v a M 0) ∧
      ν (hermO b v σ a) = (Nat.card (𝓞 F ⧸ v.asIdeal) : ENNReal) ^ (a ^ 2) * ν (hF b v σ a 0)
def CntAA : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J), SWa1 F E σ M J → Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility F E σ M J →
    ∀ (a : ℕ), 1 ≤ a → 2 * a < M → ∀ (X0 : Fin a → Fin M → E)
    (hT : ∀ i j, σ (gramE σ J X0 j i) = gramE σ J X0 i j), (gramE σ J X0).det ≠ 0 →
    ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ᶠ v in cofinite,
    ∀ (μ : Measure (Fin a → Fin M → Fv F v ⊗[F] E)), μ.IsAddHaarMeasure →
      ∃ (k K : Type) (_ : Field k) (_ : Finite k) (_ : CommRing K) (_ : Algebra k K)
        (σ' : K ≃ₐ[k] K) (J' : Matrix (Fin M) (Fin M) K) (T' : Matrix (Fin a) (Fin a) K),
        IsQuadInv k K σ' ∧ (2 : k) ≠ 0 ∧ (∀ i j, σ' (J' j i) = J' i j) ∧ IsUnit J'.det ∧
        (∀ i j, σ' (T' j i) = T' i j) ∧ IsUnit T'.det ∧
        Nat.card k = Nat.card (𝓞 F ⧸ v.asIdeal) ∧
        μ (latV b v ∩ gramH (Fv F v) σ (sigma_invol σ hCM.2.2.2) J hJ.1 ⁻¹' {z | z - hermOf (Fv F v) σ (gramE σ J X0) hT ∈ hF b v σ a 0}) =
          (Nat.card {X : Fin a → Fin M → K // ffGram (σ' : K →+* K) J' X = T'} : ENNReal) *
            μ (lamF b v a M 0)
end PI.VolStabS


