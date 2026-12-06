-- Prove2me | solution 1 for GlobalTheory.BigNZ.exists_I_ne_zero_kind
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:06:20.871498+00:00
-- url     : https://prove2.me/submissions/3db2897c-c9cd-4748-837f-313a8ea6e05d

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_d6.hex_ac.Thm_GlobalTheory_BigNZ_Fam_acts
import Theorems.hex_1c.hex_ab.Thm_GlobalTheory_BigNZ_I_om
import Theorems.hex_9f.hex_5f.Thm_GlobalTheory_BigNZ_I_update_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.BigNZ
section Generic
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ}
end Pair
end Generic
end GlobalTheory.BigNZ
end
end
section
noncomputable section
namespace GlobalTheory.BigNZ
section Generic
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ}
end Pair
end Generic
end GlobalTheory.BigNZ
end
end
section
noncomputable section
namespace GlobalTheory.BigNZ
section Generic
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ}
end Pair
end Generic
end GlobalTheory.BigNZ
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
theorem solution (hM : IsMatched B G X om om' R Rf) (hc : OneConst B G X om om' R Rf)
    (hco : Coinv B G X om om' Rf) {H : Set (UA σ G.W.J)} (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    (P : ∀ v : Pl F, ((Fin a × Fin (a + a') → Fv F v) → ℂ) → Prop)
    (hP : ∀ v ∈ X.T, ∀ φ₀ ∈ SB _, ∃ φ₂ ∈ SB _, P v φ₂ ∧ ∃ k ∈ H, ∃ φ₃ ∈ SB _,
      Acts (evFin F v) (om (1, k)) φ₂ φ₃ ∧ Rf.p v φ₃ = Rf.p v φ₀)
    {f} (hf : f ∈ G.M.Pol B.ψ B.emb)
    (h0 : ∃ φ, IsFinPart G.M X.T φ ∧ ∃ g ∈ H, G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) g ≠ 0) :
    ∃ φ, IsFinPart G.M X.T φ ∧ (∀ v ∈ X.T, P v (φ v)) ∧ ∃ g ∈ H, G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) g ≠ 0 := by
  have key : ∀ S : Finset (Pl F), S ⊆ X.T → ∃ φ, IsFinPart G.M X.T φ ∧ (∀ v ∈ S, P v (φ v)) ∧
      ∃ g ∈ H, G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) g ≠ 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ => h0.imp fun φ h => ⟨h.1, by simp, h.2⟩
    | insert v S _ ih =>
      intro hS
      have hv : v ∈ X.T := hS (Finset.mem_insert_self _ _)
      obtain ⟨φ, hφ, h1, g, hg, hne⟩ := ih ((Finset.subset_insert _ _).trans hS)
      obtain ⟨φ₂, h2, h3, k, hk, φ₃, h4, ha, e⟩ := hP v hv (φ v) (hφ.1 v)
      refine ⟨Function.update φ v φ₂, hφ.update hv h2, fun u hu => ?_, g * k, hmul _ hg _ hk, ?_⟩
      · by_cases e : u = v
        · subst e; rwa [Function.update_self]
        · rw [Function.update_of_ne e]; exact h1 u ((Finset.mem_insert.1 hu).resolve_left e)
      · rwa [← I_om, hφ.fam.acts hM.triple.geo.hM f h2 ha, I_update_eq hM hc hco hf hφ.fam h4 (hφ.1 v) e,
          Function.update_eq_self]
  exact key _ subset_rfl
