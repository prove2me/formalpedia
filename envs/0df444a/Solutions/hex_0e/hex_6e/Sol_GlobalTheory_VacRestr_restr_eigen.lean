-- Prove2me | solution 1 for GlobalTheory.VacRestr.restr_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:11.110597+00:00
-- url     : https://prove2.me/submissions/1381e8de-3542-46ab-8de2-b75eb808ae54

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionDarboux
import Theorems.hex_ce.hex_5b.Thm_GlobalTheory_VacRestr_cA_incM
import Theorems.hex_2e.hex_b4.Thm_GlobalTheory_VacRestr_ext_add
import Theorems.hex_11.hex_77.Thm_GlobalTheory_VacRestr_ext_dot
import Theorems.hex_f7.hex_c0.Thm_GlobalTheory_VacRestr_ext_map
import Theorems.hex_7e.hex_a0.Thm_GlobalTheory_VacRestr_mul_mem_latAtV
import Theorems.hex_6b.hex_4b.Thm_GlobalTheory_symp_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d n₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ) (M₁ : Model σ X₁ W),
    H.IsAdapted σ B X X₁ j₀ j₁ →
    ∀ (j : Fin n₁ × Fin d → Fin n × Fin d) (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J)) (Fin n × Fin d)),
      Function.Injective j →
      (∀ z, co.e (incM F H.ι * z) = (Function.extend j (M₁.co.e z).1 0, Function.extend j (M₁.co.e z).2 0)) →
      ∀ (v : Pl F) (φ : (Fin n × Fin d → Fv F v) → ℂ) (θ : 𝓞 E),
        (∀ γ ∈ latAtV X W v, schr (GlobalTheory.LatVac.psiAt B.ψ v) (GlobalTheory.LatVac.locCo co v γ) φ =
          B.ψ (⅟(2 : AF F) * symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X.J) (incM F W.J) γ γ) • φ) →
        ∀ z ∈ latAtV X₁ W v, schr (GlobalTheory.LatVac.psiAt B.ψ v) (GlobalTheory.LatVac.locCo M₁.co v z) (fun y => φ (Function.extend j y 0)) =
          B.ψ (⅟(2 : AF F) * symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X₁.J) (incM F W.J) z z) •
            (fun y => φ (Function.extend j y 0)) := by
  intro F E _ _ _ _ _ σ B n d n₁ X W X₁ H j₀ j₁ M₁ hH j co hj hco v φ θ heig z hz
  have hγ := GlobalTheory.VacRestr.mul_mem_latAtV X W X₁ H.ι hH.low v z hz
  have hloc : GlobalTheory.LatVac.locCo co v (incM F H.ι * z) =
      (Function.extend j (GlobalTheory.LatVac.locCo M₁.co v z).1 0, Function.extend j (GlobalTheory.LatVac.locCo M₁.co v z).2 0) := by
    simp only [GlobalTheory.LatVac.locCo, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hco]
    exact Prod.ext (GlobalTheory.VacRestr.ext_map hj _ (map_zero _) _) (GlobalTheory.VacRestr.ext_map hj _ (map_zero _) _)
  have htw : symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X.J) (incM F W.J) (incM F H.ι * z) (incM F H.ι * z) =
      symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X₁.J) (incM F W.J) z z := by
    rw [GlobalTheory.symp_mul_left, GlobalTheory.VacRestr.cA_incM, ← hH.gram]
    congr 1
    simp only [incM]
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  funext y
  have h := congrFun (heig _ hγ) (Function.extend j y 0)
  rw [hloc, htw] at h
  simp only [schr, Pi.smul_apply, smul_eq_mul] at h ⊢
  rwa [GlobalTheory.VacRestr.ext_dot hj, GlobalTheory.VacRestr.ext_dot hj, GlobalTheory.VacRestr.ext_add hj] at h
