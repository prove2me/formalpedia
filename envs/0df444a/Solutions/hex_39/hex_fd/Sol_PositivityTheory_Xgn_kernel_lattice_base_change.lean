-- Prove2me | solution 1 for PositivityTheory.Xgn.kernel_lattice_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:55:48.332653+00:00
-- url     : https://prove2.me/submissions/a960a675-0371-4add-affb-35710677590c

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_6b.hex_c7.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_span
import Theorems.hex_4e.hex_59.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_smul_mem
import Theorems.hex_4c.hex_6c.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_map_mem
import Theorems.hex_5f.hex_da.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_exists_section
import Theorems.hex_20.hex_cb.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_key
import Theorems.hex_5a.hex_13.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_van
import Theorems.hex_1f.hex_dc.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_char
import Theorems.hex_42.hex_17.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_van_le
import Theorems.hex_6f.hex_12.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_char_le
import Theorems.hex_cd.hex_25.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_bc_van
import Theorems.hex_e9.hex_b9.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_bc_char
import Theorems.hex_f5.hex_80.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_kk
import Theorems.hex_a6.hex_76.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory.Xgn.KernelLatticeBaseChange
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → D.Good₁ R p χ → ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → ∀ τ, (∀ i, (D.bc RC).kk τ i = spanOver RC (bcMap Ω C _ '' D.kk τ i)) ∧ ∀ i, (D.bc RC).stepGraph τ (fun a => algebraMap Ω C (χ τ a)) i = spanOver RC (Prod.map (algebraMap Ω C) (bcMap Ω C _) '' D.stepGraph τ (χ τ) i) := by
  intro o Ω _ _ _ F _ _ _ n Sg r s D R p w χ hχ hB hG C _ _ _ _ RC _ τ
  obtain ⟨-, -, -, -, hχ⟩ := hχ
  obtain ⟨hχ0, hχ1, -⟩ := hχ τ
  have hth := (hB.th τ).1
  have hv0 : ∀ g : (Fin n → F) → Ω, g ∈ vanSub Ω F n 0 ↔ g 0 = 0 := fun g =>
    ⟨fun h => mem_van.1 h 0 fun _ _ => rfl, fun h => mem_van.2 fun x hx => by
      rw [show x = 0 from funext fun j => hx j (Nat.zero_le _)]
      exact h⟩
  obtain ⟨σ, hσ⟩ := exists_section R (D.Th τ) D.M (vanSub Ω F n 0) _
    (fun a ha => (hB.stable τ a ha).2.2) hB.freeM (hG.van 0)
    (fun g hg hg' => (hth g).2 ⟨hg, (hv0 g).1 hg'⟩)
  have hσ' : ∀ x ∈ D.Th τ, x.1 ∈ D.M ∧ (x.1, σ x.1) ∈ D.Th τ := fun x hx => by
    obtain ⟨h1, h2⟩ := (hth x.1).1 ⟨x.2, hx⟩
    exact ⟨h1, hσ _ h1 ((hv0 _).2 h2)⟩
  have hχ1' : algebraMap Ω C (χ τ 1) = 1 := by rw [hχ1, map_one]
  refine ⟨fun i => le_antisymm ?_ ?_, fun i => le_antisymm ?_ ?_⟩
  · intro m hm
    obtain ⟨g, h1, h2⟩ := (mem_kk _ _ _ _).1 hm
    have h3 := key RC (D.Th τ) D.M (vanSub Ω F n i) (hG.van i) σ
      (fun v hv hv' => hσ v hv ((hv0 v).2 (mem_van.1 hv' 0 fun _ _ => rfl))) hσ' h1 (van_le i h2)
    refine map_mem (LinearMap.snd C _ _) ?_ h3
    rintro _ ⟨⟨g', m'⟩, ⟨h4, h5⟩, rfl⟩
    exact mem_span ⟨m', (mem_kk _ _ _ _).2 ⟨g', h4, h5⟩, rfl⟩
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨m, hm, rfl⟩, rfl⟩
    obtain ⟨g, h1, h2⟩ := (mem_kk _ _ _ _).1 hm
    exact (mem_kk _ _ _ _).2 ⟨a • bcMap Ω C _ g,
      AddSubgroup.subset_closure ⟨a, ha, _, ⟨(g, m), h1, rfl⟩, rfl⟩,
      Submodule.smul_mem _ _ (bc_van h2)⟩
  · rintro ⟨c, m⟩ hm
    obtain ⟨g, h1, h2, rfl⟩ :=
      (mem_step (D.bc RC) τ (χ := fun a => algebraMap Ω C (χ τ a)) hχ1' i c m).1 hm
    have hc0 : ∀ v ∈ charSub (χ τ) i, v 0 = 0 := fun v hv => by
      obtain ⟨d, hd⟩ := mem_char.1 hv
      simpa [hχ0] using mem_van.1 hd 0 fun _ _ => rfl
    have h3 := key RC (D.Th τ) D.M (charSub (χ τ) i) (hG.char τ i) σ
      (fun v hv hv' => hσ v hv ((hv0 v).2 (hc0 v hv'))) hσ' h1 (char_le _ i h2)
    refine map_mem ((LinearMap.proj (R := C) (φ := fun _ : Fin n → F => C) (Pi.single i 1)).prodMap
      LinearMap.id) ?_ h3
    rintro _ ⟨⟨g', m'⟩, ⟨h4, h5⟩, rfl⟩
    exact mem_span ⟨(g' (Pi.single i 1), m'), (mem_step D τ hχ1 i _ _).2 ⟨g', h4, h5, rfl⟩, rfl⟩
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨⟨c, m⟩, hm, rfl⟩, rfl⟩
    obtain ⟨g, h1, h2, rfl⟩ := (mem_step D τ hχ1 i c m).1 hm
    exact (mem_step (D.bc RC) τ (χ := fun a => algebraMap Ω C (χ τ a)) hχ1' i _ _).2
      ⟨a • bcMap Ω C _ g, AddSubgroup.subset_closure ⟨a, ha, _, ⟨(g, m), h1, rfl⟩, rfl⟩,
        Submodule.smul_mem _ _ (bc_char h2), rfl⟩
end PositivityTheory.Xgn
