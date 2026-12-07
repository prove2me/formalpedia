-- Prove2me | Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:20.641534+00:00
-- url     : https://prove2.me/theorems/43a582a7-56cf-55fe-80d2-34ef46857adb
-- title:
--   Kernel Cond Glob
-- statement:
--   Definitions and structural lemmas for Kernel Cond Glob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/KernelCondGlob.lean

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_3d.hex_9b.Def_GroundTheory_GlobalFields_SemilocalAlgebras_ContinuousCompletionMap
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
def HeckeRel {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (L : Fin r → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra K (L i)]
    (β : ∀ i, GroundTheory.Global.HeckeCharacter (L i)) (c : Fin r → ℤ) : Prop :=
  (∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ u, u ∉ S₀ → u ≠ v → ∀ s : ℂ, 1 < s.re →
    ∏ i, ∏ w : GroundTheory.Global.SemiLocal.PlacesOver (L i) u,
        (1 - (β i).coeff w.1.asIdeal * (Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) ^ (c i) =
      ∏ i, ∏ w : GroundTheory.Global.SemiLocal.PlacesOver (L i) u, (1 - (Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) ^ (c i)) ∧
  ∀ (u : HeightOneSpectrum (𝓞 K)) (y : (u.adicCompletion K)ˣ),
    ∏ i, ∏ w : GroundTheory.Global.SemiLocal.PlacesOver (L i) u,
      (((β i).localComponent w.1 (Units.map (GroundTheory.Global.SemiLocal.completionMap u w.1).toMonoidHom y) : Circle) : ℂ)
        ^ (c i) = 1
section Defs
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
def KernelCondTw {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPlaceOver A v) (ψ : AddChar (v.adicCompletion K) Circle) (Z : Set ℂˣ) : Prop :=
  ∀ (r : ℕ) (L : Fin r → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra (L i) Ω]
    [∀ i, IsAlgClosure (L i) Ω] [∀ i, Algebra K (L i)] [∀ i, IsScalarTower K (L i) Ω]
    (v' : ∀ i, HeightOneSpectrum (𝓞 (L i))) (h' : ∀ i, IsPlaceOver A (v' i)), (∀ i, IsLocalExt (L i) h) →
    ∀ (ψ' : ∀ i, AddChar ((v' i).adicCompletion (L i)) Circle), (∀ i, Continuous (ψ' i)) →
    (∀ i (z : L i), ψ' i (algebraMap (L i) _ z) = ψ (algebraMap K _ (Algebra.trace K (L i) z))) →
    ∀ (a : ∀ i, Weil (h' i) →* ((v' i).adicCompletion (L i))ˣ) (ha : ∀ i, IsLocalArtin (h' i) (a i))
      (χ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ) (hχ : ∀ i, IsSmoothChar (χ i)) (c : Fin r → ℤ)
      (x x₀ : Fin r → WD h),
      (∃ z ∈ Z, ∃ φ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ, (∀ i, IsOfFinOrder (φ i)) ∧
        ∀ i (σ' : Weil (h' i)) (σ : Weil h), (∀ w : Ω, (σ : G K Ω) w = (σ' : G (L i) Ω) w) →
          χ i (a i σ') = φ i (a i σ') * GlobalTheory.WeilDeligne.unrChar h z σ) →
      (∀ i, Induces (WD.lpOfChar (h' i) ((χ i).comp (a i)) ((ha i).smooth (hχ i))) (x i)) →
      (∀ i, Induces (WD.lpOfChar (h' i) ((1 : ((v' i).adicCompletion (L i))ˣ →* ℂˣ).comp (a i))
        ((ha i).smooth (isSmoothChar_of_isUnram fun _ _ => rfl))) (x₀ i)) →
      (∀ σ, ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
        ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) →
      ∀ (t : ℝ) (e e₀ : Fin r → ℂ), 0 < t → (∀ i, IsTateMeas (ψ' i) t (χ i) (e i)) →
        (∀ i, IsTateMeas (ψ' i) t 1 (e₀ i)) → ∏ i, (e i / e₀ i) ^ (c i) = 1
def KernelCondFin {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPlaceOver A v) (ψ : AddChar (v.adicCompletion K) Circle) : Prop :=
  ∀ (r : ℕ) (L : Fin r → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra (L i) Ω]
    [∀ i, IsAlgClosure (L i) Ω] [∀ i, Algebra K (L i)] [∀ i, IsScalarTower K (L i) Ω]
    (v' : ∀ i, HeightOneSpectrum (𝓞 (L i))) (h' : ∀ i, IsPlaceOver A (v' i)), (∀ i, IsLocalExt (L i) h) →
    ∀ (ψ' : ∀ i, AddChar ((v' i).adicCompletion (L i)) Circle), (∀ i, Continuous (ψ' i)) →
    (∀ i (z : L i), ψ' i (algebraMap (L i) _ z) = ψ (algebraMap K _ (Algebra.trace K (L i) z))) →
    ∀ (a : ∀ i, Weil (h' i) →* ((v' i).adicCompletion (L i))ˣ) (ha : ∀ i, IsLocalArtin (h' i) (a i))
      (χ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ) (hχ : ∀ i, IsSmoothChar (χ i))
      (_hfin : ∀ i, IsOfFinOrder (χ i)) (c : Fin r → ℤ)
      (x x₀ : Fin r → WD h),
      (∀ i, Induces (WD.lpOfChar (h' i) ((χ i).comp (a i)) ((ha i).smooth (hχ i))) (x i)) →
      (∀ i, Induces (WD.lpOfChar (h' i) ((1 : ((v' i).adicCompletion (L i))ˣ →* ℂˣ).comp (a i))
        ((ha i).smooth (isSmoothChar_of_isUnram fun _ _ => rfl))) (x₀ i)) →
      (∀ σ, ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
        ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) →
      ∀ (t : ℝ) (e e₀ : Fin r → ℂ), 0 < t → (∀ i, IsTateMeas (ψ' i) t (χ i) (e i)) →
        (∀ i, IsTateMeas (ψ' i) t 1 (e₀ i)) → ∏ i, (e i / e₀ i) ^ (c i) = 1
def KernelCondGlob {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPlaceOver A v) (ψ : AddChar (v.adicCompletion K) Circle)
    (F' : IntermediateField K Ω) : Prop :=
  ∀ (r : ℕ) (L : Fin r → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra (L i) Ω]
    [∀ i, IsAlgClosure (L i) Ω] [∀ i, Algebra K (L i)] [∀ i, IsScalarTower K (L i) Ω]
    (v' : ∀ i, HeightOneSpectrum (𝓞 (L i))) (h' : ∀ i, IsPlaceOver A (v' i)), (∀ i, IsLocalExt (L i) h) →
    (∀ i (y : L i), algebraMap (L i) Ω y ∈ F') →
    ∀ (ψ' : ∀ i, AddChar ((v' i).adicCompletion (L i)) Circle), (∀ i, Continuous (ψ' i)) →
    (∀ i (z : L i), ψ' i (algebraMap (L i) _ z) = ψ (algebraMap K _ (Algebra.trace K (L i) z))) →
    ∀ (a : ∀ i, Weil (h' i) →* ((v' i).adicCompletion (L i))ˣ) (ha : ∀ i, IsLocalArtin (h' i) (a i))
      (χ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ) (hχ : ∀ i, IsSmoothChar (χ i))
      (hfin : ∀ i, IsOfFinOrder (χ i))
      (hker : ∀ i (σ' : Weil (h' i)), (∀ y ∈ F', ((σ' : Weil (h' i)) : G (L i) Ω) y = y) → χ i (a i σ') = 1)
      (c : Fin r → ℤ)
      (x x₀ : Fin r → WD h),
      (∀ i, Induces (WD.lpOfChar (h' i) ((χ i).comp (a i)) ((ha i).smooth (hχ i))) (x i)) →
      (∀ i, Induces (WD.lpOfChar (h' i) ((1 : ((v' i).adicCompletion (L i))ˣ →* ℂˣ).comp (a i))
        ((ha i).smooth (isSmoothChar_of_isUnram fun _ _ => rfl))) (x₀ i)) →
      (∀ σ, ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
        ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) →
      ∀ (t : ℝ) (e e₀ : Fin r → ℂ), 0 < t → (∀ i, IsTateMeas (ψ' i) t (χ i) (e i)) →
        (∀ i, IsTateMeas (ψ' i) t 1 (e₀ i)) → ∏ i, (e i / e₀ i) ^ (c i) = 1
def KernelCondStd {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPlaceOver A v) (F' : IntermediateField K Ω) : Prop :=
  ∀ (r : ℕ) (L : Fin r → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra (L i) Ω]
    [∀ i, IsAlgClosure (L i) Ω] [∀ i, Algebra K (L i)] [∀ i, IsScalarTower K (L i) Ω]
    (v' : ∀ i, HeightOneSpectrum (𝓞 (L i))) (h' : ∀ i, IsPlaceOver A (v' i)), (∀ i, IsLocalExt (L i) h) →
    (∀ i (y : L i), algebraMap (L i) Ω y ∈ F') →
    ∀ (a : ∀ i, Weil (h' i) →* ((v' i).adicCompletion (L i))ˣ) (ha : ∀ i, IsLocalArtin (h' i) (a i))
      (χ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ) (hχ : ∀ i, IsSmoothChar (χ i))
      (hfin : ∀ i, IsOfFinOrder (χ i))
      (hker : ∀ i (σ' : Weil (h' i)), (∀ y ∈ F', ((σ' : Weil (h' i)) : G (L i) Ω) y = y) → χ i (a i σ') = 1)
      (c : Fin r → ℤ) (x x₀ : Fin r → WD h),
      (∀ i, Induces (WD.lpOfChar (h' i) ((χ i).comp (a i)) ((ha i).smooth (hχ i))) (x i)) →
      (∀ i, Induces (WD.lpOfChar (h' i) ((1 : ((v' i).adicCompletion (L i))ˣ →* ℂˣ).comp (a i))
        ((ha i).smooth (isSmoothChar_of_isUnram fun _ _ => rfl))) (x₀ i)) →
      (∀ σ, ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
        ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) →
      (∏ i, (GroundTheory.LocalField.localEpsilon (χ i) (GroundTheory.Global.localAdelicChar (L i) (v' i)) 0 /
          GroundTheory.LocalField.localEpsilon 1 (GroundTheory.Global.localAdelicChar (L i) (v' i)) 0) ^ (c i) = 1) ∧
        ∀ b : Kˣ, ∏ i, ((χ i (Units.map (algebraMap (L i) ((v' i).adicCompletion (L i))).toMonoidHom
          (Units.map (algebraMap K (L i)).toMonoidHom b)) : ℂˣ) : ℂ) ^ (c i) = 1
def HasHeckeLift {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPlaceOver A v) (F' : IntermediateField K Ω) : Prop :=
  ∀ (r : ℕ) (L : Fin r → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra (L i) Ω]
    [∀ i, IsAlgClosure (L i) Ω] [∀ i, Algebra K (L i)] [∀ i, IsScalarTower K (L i) Ω]
    (v' : ∀ i, HeightOneSpectrum (𝓞 (L i))) (h' : ∀ i, IsPlaceOver A (v' i)), (∀ i, IsLocalExt (L i) h) →
    (∀ i (y : L i), algebraMap (L i) Ω y ∈ F') →
    ∀ (a : ∀ i, Weil (h' i) →* ((v' i).adicCompletion (L i))ˣ) (ha : ∀ i, IsLocalArtin (h' i) (a i))
      (χ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ) (hχ : ∀ i, IsSmoothChar (χ i))
      (hfin : ∀ i, IsOfFinOrder (χ i))
      (hker : ∀ i (σ' : Weil (h' i)), (∀ y ∈ F', ((σ' : Weil (h' i)) : G (L i) Ω) y = y) → χ i (a i σ') = 1)
      (c : Fin r → ℤ) (x x₀ : Fin r → WD h),
      (∀ i, Induces (WD.lpOfChar (h' i) ((χ i).comp (a i)) ((ha i).smooth (hχ i))) (x i)) →
      (∀ i, Induces (WD.lpOfChar (h' i) ((1 : ((v' i).adicCompletion (L i))ˣ →* ℂˣ).comp (a i))
        ((ha i).smooth (isSmoothChar_of_isUnram fun _ _ => rfl))) (x₀ i)) →
      (∀ σ, ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
        ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) →
      ∃ β : ∀ i, GroundTheory.Global.HeckeCharacter (L i), (∀ i, IsOfFinOrder (β i)) ∧
        (∀ i, Circle.toUnits.comp ((β i).localComponent (v' i)).toMonoidHom = χ i) ∧
        (∀ i, (v' i).asIdeal.LiesOver v.asIdeal) ∧
        (∀ i (w : GroundTheory.Global.SemiLocal.PlacesOver (L i) v), w.1 = v' i) ∧
        HeckeRel v L β c ∧
        ∀ b : Kˣ, ∏ i, ((χ i (Units.map (algebraMap (L i) ((v' i).adicCompletion (L i))).toMonoidHom
          (Units.map (algebraMap K (L i)).toMonoidHom b)) : ℂˣ) : ℂ) ^ (c i) = 1
end Defs
end PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
end


