-- Prove2me | solution 1 for GlobalTheory.HeckeIso.exists_avg_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:20:53.160459+00:00
-- url     : https://prove2.me/submissions/c05ab592-32cf-4a1e-bb42-718e28ee5c91

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_ea.hex_41.Thm_GlobalTheory_HeckeIso_avgN_apply
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_HeckeIso_avgN_fixed
import Theorems.hex_39.hex_35.Thm_GlobalTheory_HeckeIso_avgN_of_fixed
import Theorems.hex_51.hex_9a.Thm_GlobalTheory_HeckeIso_avgN_translate
import Theorems.hex_87.hex_85.Thm_GlobalTheory_HeckeIso_avgN_indep
import Theorems.hex_02.hex_5d.Thm_GlobalTheory_HeckeIso_exists_normal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.HeckeIso
theorem _root_.solution (ρ : G →* Module.End ℂ V) (hfin : ∀ x, (Set.range fun k => ρ k x).Finite) :
    ∃ P : Module.End ℂ V, (∀ x k, ρ k (P x) = P x) ∧ (∀ x, (∀ k, ρ k x = x) → P x = x) ∧
      (∀ x k, P (ρ k x) = P x) ∧
      ∀ x y, ∃ (ι : Type) (_ : Fintype ι) (k : ι → G) (c : ℂ),
        P x = c • ∑ i, ρ (k i) x ∧ P y = c • ∑ i, ρ (k i) y := by
  choose N hN1 hN2 hN3 using fun x => exists_normal ρ x (hfin x)
  letI F1 : ∀ x, Fintype (G ⧸ N x) := fun x => Fintype.ofFinite _
  letI F2 : ∀ x y, Fintype (G ⧸ (N x ⊓ N y)) := fun x y => Fintype.ofFinite _
  have h2 : ∀ x y, avgN ρ (N x) x = avgN ρ (N x ⊓ N y) x ∧ avgN ρ (N y) y = avgN ρ (N x ⊓ N y) y :=
    fun x y => ⟨avgN_indep ρ _ _ (hN3 x) (fun s hs => hN3 x s hs.1),
      avgN_indep ρ _ _ (hN3 y) (fun s hs => hN3 y s hs.2)⟩
  obtain ⟨p, hp⟩ : ∃ p : V → V, ∀ x, p x = avgN ρ (N x) x := ⟨_, fun _ => rfl⟩
  let P : Module.End ℂ V :=
    { toFun := p
      map_add' := fun x y => by
        rw [hp, hp, hp, (h2 x y).1, (h2 x y).2, ← map_add]
        exact avgN_indep ρ _ _ (hN3 _) (fun s hs => by rw [map_add, hN3 x s hs.1, hN3 y s hs.2])
      map_smul' := fun c x => by
        rw [hp, hp, RingHom.id_apply, ← map_smul]
        exact avgN_indep ρ _ _ (hN3 _) (fun s hs => by rw [map_smul, hN3 x s hs]) }
  have hP : ∀ x, P x = avgN ρ (N x) x := hp
  refine ⟨P, fun x k => ?_, fun x hx => ?_, fun x k => ?_, fun x y => ?_⟩
  · rw [hP]; exact avgN_fixed ρ _ (hN3 x) k
  · rw [hP]; exact avgN_of_fixed ρ _ hx
  · rw [hP, hP, (h2 (ρ k x) x).1, (h2 (ρ k x) x).2]
    exact avgN_translate ρ (N (ρ k x) ⊓ N x) (fun s hs => hN3 x s hs.2) k
  · refine ⟨G ⧸ (N x ⊓ N y), F2 x y, fun q => q.out, (Fintype.card (G ⧸ (N x ⊓ N y)) : ℂ)⁻¹, ?_, ?_⟩
    · rw [hP, (h2 x y).1, avgN_apply]
    · rw [hP, (h2 x y).2, avgN_apply]
end GlobalTheory.HeckeIso
