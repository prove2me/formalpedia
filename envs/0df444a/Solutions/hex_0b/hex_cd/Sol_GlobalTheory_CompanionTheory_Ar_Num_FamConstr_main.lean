-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamConstr.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:42.19164+00:00
-- url     : https://prove2.me/submissions/ed54564f-9b84-4a06-a0d2-91e4afcb0f38

import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AffineGenerators
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFacts
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_sup
import Theorems.hex_4c.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_inf
import Theorems.hex_79.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_prod
import Theorems.hex_d0.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_comap
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_map
import Theorems.hex_70.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_top
import Theorems.hex_e2.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_bot
import Theorems.hex_9c.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_sub
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_std
import Theorems.hex_93.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_dual
import Theorems.hex_ba.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_exists_gens
import Theorems.hex_34.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_af_gens
import Theorems.hex_16.hex_04.Thm_UpperTheory_Reformulated_B_AffineGenerators_af_gens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamConstr
namespace GlobalTheory.CompanionTheory.Ar.Num.FamConstr
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω), Function.Injective (algebraMap O Ω) → ∀ {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ} (p : ℕ), p.Prime → ∀ (w : O) (χ : Sg → F → O) (φ : Equiv.Perm Sg) (D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s), IsLatticeFamily O x p w χ φ D → IsLatFamily O x (fun c => (D c).l1 (chartRing O (mseg x) c) p) ∧ ∀ τ, IsLatFamily O x (fun c => (D c).af (chartRing O (mseg x) c) p (fun a => algebraMap O Ω (χ τ a))) ∧ (∀ i, IsLatFamily O x (fun c => (D c).xId (fun a => algebraMap O Ω (χ τ a)) i) ∧ IsLatFamily O x (fun c => (D c).stepGraph τ (fun a => algebraMap O Ω (χ τ a)) i)) ∧ (∀ i, IsLatFamily O x (fun c => (D c).kk τ i)) ∧ IsLatFamily O x (fun c => dotDual (chartRing O (mseg x) c) ((D c).lie τ)) ∧ ((∀ c, mseg x c ≠ 0 → (D c).Good₁ (chartRing O (mseg x) c) p (fun τ a => algebraMap O Ω (χ τ a))) → IsLatFamily O x (fun c => (D c).hh (chartRing O (mseg x) c) p (fun a => algebraMap O Ω (χ τ a))) ∧ IsLatFamily O x (fun c => (D c).imH (chartRing O (mseg x) c) p τ (fun a => algebraMap O Ω (χ τ a)))) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x _ F _ _ _ n Sg _ r s p _ w χ φ D h
  have hl1 : IsLatFamily O x (fun c => (D c).l1 (chartRing O (mseg x) c) p) := by
    have := sup O h.famM (map O (DistribMulAction.toAddMonoidHom ((Fin n → F) → Ω) (p : Ω))
      (fun a v => smul_comm _ _ _) (std O (x := x) (Fin n → F)))
    exact this
  have haf : ∀ χ' : F → Ω, IsLatFamily O x (fun c => (D c).af (chartRing O (mseg x) c) p χ') := by
    intro χ'
    have := comap O (linMap n χ').toAddMonoidHom (fun a v => map_smul (linMap n χ') a v) hl1
    exact this
  refine ⟨hl1, fun τ => ⟨haf _, fun i => ⟨?_, ?_⟩, fun i => ?_, ?_, fun hg => ?_⟩⟩
  · have := comap O (LinearMap.toSpanSingleton Ω ((Fin n → F) → Ω)
      fun y => algebraMap O Ω (χ τ (y i))).toAddMonoidHom (fun a v => map_smul (LinearMap.toSpanSingleton Ω
        ((Fin n → F) → Ω) fun y => algebraMap O Ω (χ τ (y i))) a v)
      (sup O h.famM (sub O (vanSub Ω F n ((i : ℕ) + 1))))
    exact this
  · have := comap O ((LinearMap.toSpanSingleton Ω ((Fin n → F) → Ω)
      fun y => algebraMap O Ω (χ τ (y i))).toAddMonoidHom.prodMap (AddMonoidHom.id (Fin (r τ) → Ω)))
      (fun a v => Prod.ext (map_smul (LinearMap.toSpanSingleton Ω
        ((Fin n → F) → Ω) fun y => algebraMap O Ω (χ τ (y i))) a v.1) rfl)
      (sup O (h.fam τ).2.2.2.2.2.2 (prod O (sub O (vanSub Ω F n ((i : ℕ) + 1))) (bot O)))
    exact this
  · have := map O (AddMonoidHom.snd ((Fin n → F) → Ω) (Fin (r τ) → Ω)) (fun a v => rfl)
      (inf O (h.fam τ).2.2.2.2.2.2 (prod O (sub O (vanSub Ω F n i)) (top O)))
    exact this
  · exact dual O (h.fam τ).1 fun c hc => exists_gens _ _ _ ((h.base c hc).free τ).1
  · have h01 := (h.char.2.2.2.2 τ)
    have hh : IsLatFamily O x (fun c => (D c).hh (chartRing O (mseg x) c) p
        (fun a => algebraMap O Ω (χ τ a))) :=
      dual O (haf _) fun c hc => af_gens (D c) _ p _ _ (by simp [h01.1]) (by simp [h01.2])
        (hg c hc).l1 ((hg c hc).lin τ)
    refine ⟨hh, ?_⟩
    have := map O (AddMonoidHom.snd (Fin n → Ω) (Fin (s τ) → Ω)) (fun a v => rfl)
      (inf O (h.fam τ).2.2.2.2.2.1 (prod O hh (top O)))
    exact this
end GlobalTheory.CompanionTheory.Ar.Num.FamConstr
