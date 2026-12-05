-- Prove2me | solution 1 for GlobalTheory.MtIn.lvlForm_linInd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:28:40.939828+00:00
-- url     : https://prove2.me/submissions/5151dd47-5102-4a89-8d3b-b90456ef2bed

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Theorems.hex_b8.hex_46.Thm_Formalism_IndefR_Bridge_ClassPres_extL_apply
import Theorems.hex_f3.hex_4e.Thm_Formalism_IndefR_Bridge_ClassPres_linInd
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_b5.hex_db.Thm_GlobalTheory_MtIn_ext_lvlForm_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtIn
variable {G Γ W K : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K] [NumberField K]
  [StarRing K] {ι : Γ →* G} {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (pres : Bridge.ClassPres ι S σ ρ J χ) {Q : Subgroup G} {ch : Q →* ℂˣ} {G₀ : Type} [Group G₀] [Fintype G₀]
  {act : Representation K G₀ S.Forms} (tie : Bridge.ActTie ι pres Q ch act) (P : Subgroup G₀) (ψ : P →* Kˣ)
theorem solution : LinearIndependent ℂ fun a => pres.ext (lvlForm S act P ψ (Pi.single a 1)).1 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hb := Fintype.linearIndependent_iff.1 (Bridge.ClassPres.linInd pres)
  have hsum : ∑ i, (∑ a, g a * σ (S.lvlE act P ψ i a)) • pres.extL (S.basis i) = 0 := by
    have e : ∑ i, (∑ a, g a * σ (S.lvlE act P ψ i a)) • pres.extL (S.basis i) =
        ∑ a, g a • pres.ext (lvlForm S act P ψ (Pi.single a 1)).1 := by
      simp only [ext_lvlForm_single, Finset.smul_sum, smul_smul, Bridge.ClassPres.extL_apply, Finset.sum_smul]
      exact Finset.sum_comm
    rw [e, hg]
  have hc : ((S.lvlE act P ψ).map σ).mulVec g = 0 := by
    ext i
    have := hb _ hsum i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hinj : Function.Injective (S.lvlE act P ψ).mulVec :=
    (image_idempotent_spec K S.dim (S.gaMat act (lvlIdem P ψ))).1
  obtain ⟨gl, hgl⟩ := LinearMap.exists_leftInverse_of_injective (S.lvlE act P ψ).mulVecLin
    (LinearMap.ker_eq_bot.2 hinj)
  have hLE : LinearMap.toMatrix' gl * S.lvlE act P ψ = 1 := by
    have := congrArg LinearMap.toMatrix' hgl
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  have hLE' : (LinearMap.toMatrix' gl).map σ * (S.lvlE act P ψ).map σ = 1 := by
    rw [← Matrix.map_mul, hLE, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have h0 : g = 0 := by
    calc g = ((LinearMap.toMatrix' gl).map σ * (S.lvlE act P ψ).map σ).mulVec g := by
          rw [hLE', Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
  intro a
  rw [h0]
  rfl
