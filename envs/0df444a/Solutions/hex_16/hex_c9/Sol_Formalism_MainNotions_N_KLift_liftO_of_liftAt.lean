-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.liftO_of_liftAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:50.643811+00:00
-- url     : https://prove2.me/submissions/d1cff40e-15c2-4abe-92f7-f4db83f8dc59

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_e1.hex_52.Thm_Formalism_MainNotions_N_KLift_latHom_onto
import Theorems.hex_e4.hex_27.Thm_Formalism_MainNotions_N_KLift_liftO_of_liftF
import Theorems.hex_cf.hex_a8.Thm_Formalism_MainNotions_N_KLift_finDim_of_lat
import Theorems.hex_07.hex_b4.Thm_Formalism_MainNotions_N_KLift_subq_of_onto
import Theorems.hex_e4.hex_34.Thm_Formalism_MainNotions_N_KLift_trL_onto
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_46.Thm_Formalism_MainNotions_N_KHf_trL_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL]
  {e : FractionRing O ≃+* LL} {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Ow : Type} [CommRing Ow] [Algebra Ow LL] {eO : O ≃+* Ow}
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) (ι : G →* Γ)
  {P Q VP VQ : Type} [AddCommGroup P] [Module O P] [AddCommGroup Q] [Module O Q]
  [AddCommGroup VP] [Module (FractionRing O) VP] [Module O VP] [IsScalarTower O (FractionRing O) VP]
  [AddCommGroup VQ] [Module (FractionRing O) VQ] [Module O VQ] [IsScalarTower O (FractionRing O) VQ]
  [Module.Finite O P] [Module.Free O P] [Module.Finite O Q] [Module.Free O Q]
  (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
  {ρP : Representation O Γ P} {ρQ : Representation O Γ Q} {ρVP : Representation O Γ VP}
  {ρVQ : Representation O Γ VQ} {jP : P →ₗ[O] VP} {jQ : Q →ₗ[O] VQ}
  (hjP : Function.Injective jP) (hjQ : Function.Injective jQ)
  (hjeqP : ∀ γ m, jP (ρP γ m) = ρVP γ (jP m)) (hjeqQ : ∀ γ m, jQ (ρQ γ m) = ρVQ γ (jQ m))
  (hspP : ∀ v : VP, ∃ c : O, c ≠ 0 ∧ ∃ m, jP m = c • v) (hspQ : ∀ v : VQ, ∃ c : O, c ≠ 0 ∧ ∃ m, jQ m = c • v)
  {ev : P →ₗ[O] Q} {f0 : VP →ₗ[O] VQ}
  (hf0 : ∀ γ v, f0 (ρVP γ v) = ρVQ γ (f0 v)) (hcomm : ∀ m, f0 (jP m) = jQ (ev m))
include heO hjP hjQ hjeqP hjeqQ hspP hspQ hf0 hcomm
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution (ℓ : ℕ) (hp : PD.p = ℓ) (hι : Function.Bijective ι) (hev : IsEquivMap ρP ρQ ev)
    (hevs : Function.Surjective ev) {ιx : Type} {k : ℕ} (Ms : ιx → G → Matrix (Fin k) (Fin k) LL) (n : ℕ)
    (hA : Formalism.MainNotions.N.LiftAt PD (O := Ow) Ms n)
    (hcP : ∀ x, Continuous fun g => repL e ρVP ι g x)
    (hsP : Formalism.MainNotions.N.IsSubquotOfSums (repL e ρVP ι) Ms) :
    Formalism.RepresentationBoundsCohomology.JL.LiftO ℓ (finiteClassesModel e PD ι ρVP ρP jP) (finiteClassesModel e PD ι ρVQ ρQ jQ)
      (Formalism.RepresentationBoundsCohomology.JL.mapH1 ρP ρQ ev hev) n := by
  let L1 := latOf e eO jP ι heO ρVP ρP hjP hjeqP hspP
  let L2 := latOf e eO jQ ι heO ρVQ ρQ hjQ hjeqQ hspQ
  haveI := finDim_of_lat (Ow := Ow) (Qp := Qp) L1
  haveI := finDim_of_lat (Ow := Ow) (Qp := Qp) L2
  have hons : Function.Surjective (trL e f0) := trL_onto (hspQ := hspQ) (hcomm := hcomm) hevs
  have heq : ∀ g v, trL e f0 (repL e ρVP ι g v) = repL e ρVQ ι g (trL e f0 v) := fun g v => hf0 (ι g) v
  have hcQ : ∀ y, Continuous fun g => repL e ρVQ ι g y := by
    intro y
    obtain ⟨x, rfl⟩ := hons y
    have h : (fun g => repL e ρVQ ι g (trL e f0 x)) = fun g => trL e f0 (repL e ρVP ι g x) :=
      funext fun g => (heq g x).symm
    rw [h]
    exact (trL_cont e f0).comp (hcP x)
  have hsQ := subq_of_onto (trL e f0) hons heq hsP
  exact liftO_of_liftF PD ι heO hjP hjQ hjeqP hjeqQ hspP hspQ hf0 hcomm ℓ hp hι hev n
    (hA (TrV e VP) (repL e ρVP ι) L1 hcP hsP (TrV e VQ) (repL e ρVQ ι) L2 hcQ hsQ
      (latHom ι heO hjP hjQ hjeqP hjeqQ hspP hspQ hf0 hcomm)
      (latHom_onto ι heO hjP hjQ hjeqP hjeqQ hspP hspQ hf0 hcomm hevs))
end Formalism.MainNotions.N.KLift
