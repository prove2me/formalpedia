-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_gen_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:16:43.216419+00:00
-- url     : https://prove2.me/submissions/a2b2613d-cf62-417a-af1f-3e50dbc648ad

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
import Theorems.hex_ba.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull_iff
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X A K₀ : Scheme.{0}} {L₁ : LB X} {L₂ : LB X} {L₀ : LB K₀}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {Xp : Scheme.{0}} {L₂' : LB Xp} (ψ : X ⟶ Xp) (F₁ : K₀ ⟶ X) (F₂ : K₀ ⟶ Xp)
    (ι : A ⟶ K₀) (jA : A ⟶ X) (h₁ : ι ≫ F₁ = jA) (h₂ : ι ≫ F₂ = jA ≫ ψ) (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB)
    (hL₂ : L₂'.IsLB)
    (w₁ : LB.Iso L₀ (L₁.pull F₁)) (w₂ : LB.Iso L₀ (L₂'.pull F₂)) (p₁ : PGen w₁) (p₂ : PGen w₂) :
    ∃ r : LB.Gen ((LB.div (L₂'.pull ψ) L₁).pull jA),
      ∀ (Z : Scheme.{0}) (f : Z ⟶ A) (z : Z) (j : L₂'.ι) (k : L₁.ι) (k₂ : L₀.ι), ψ (jA (f z)) ∈ L₂'.U j →
        jA (f z) ∈ L₁.U k → ι (f z) ∈ L₀.U k₂ →
        gm f z _ (r.s (fun _ => ((fun _ => j), k))) = gw w₂ (f ≫ ι) z j k₂ * (gw w₁ (f ≫ ι) z k k₂)⁻¹ := by
  have pt₁ : ∀ y, F₁ (ι y) = jA y := fun y => congrArg (fun g => g y) h₁
  have pt₂ : ∀ y, F₂ (ι y) = ψ (jA y) := fun y => congrArg (fun g => g y) h₂
  have glue : ∀ (J : PUnit → (PUnit → L₂'.ι) × L₁.ι), ∃ s : Γ(A, ((LB.div (L₂'.pull ψ) L₁).pull jA).U J)ˣ,
      ∀ (Z : Scheme.{0}) (f : Z ⟶ A) (z : Z) (k₂ : L₀.ι), f z ∈ ((LB.div (L₂'.pull ψ) L₁).pull jA).U J →
        ι (f z) ∈ L₀.U k₂ →
        gm f z _ s = gw w₂ (f ≫ ι) z ((J ⟨⟩).1 ⟨⟩) k₂ * (gw w₁ (f ≫ ι) z (J ⟨⟩).2 k₂)⁻¹ := by
    intro J
    set Vo := ((LB.div (L₂'.pull ψ) L₁).pull jA).U J
    have memV : ∀ y, y ∈ Vo ↔ ψ (jA y) ∈ L₂'.U ((J ⟨⟩).1 ⟨⟩) ∧ jA y ∈ L₁.U (J ⟨⟩).2 := fun y => by
      rw [mem_pull_iff (M := LB.div (L₂'.pull ψ) L₁) jA J y]
      exact and_congr (mem_pull_iff ψ _ (jA y)) Iff.rfl
    let W : L₀.ι → A.Opens := fun k₂ => Vo ⊓ ι ⁻¹ᵁ L₀.U k₂
    have l₀ : ∀ k₂, W k₂ ≤ Vo := fun _ => inf_le_left
    have l₁ : ∀ k₂, W k₂ ≤ ι ⁻¹ᵁ ((L₁.pull F₁).U (fun _ => (J ⟨⟩).2) ⊓ L₀.U k₂) := fun k₂ y hy =>
      ⟨(mem_pull_iff F₁ _ (ι y)).2 (by rw [pt₁]; exact ((memV y).1 hy.1).2), hy.2⟩
    have l₂ : ∀ k₂, W k₂ ≤ ι ⁻¹ᵁ ((L₂'.pull F₂).U (fun _ => (J ⟨⟩).1 ⟨⟩) ⊓ L₀.U k₂) := fun k₂ y hy =>
      ⟨(mem_pull_iff F₂ _ (ι y)).2 (by rw [pt₂]; exact ((memV y).1 hy.1).1), hy.2⟩
    let u : ∀ k₂, Γ(A, W k₂)ˣ := fun k₂ =>
      res (l₂ k₂) (pullU ι _ (w₂.s (fun _ => (J ⟨⟩).1 ⟨⟩, k₂))) *
        (res (l₁ k₂) (pullU ι _ (w₁.s (fun _ => (J ⟨⟩).2, k₂))))⁻¹
    have hu : ∀ (Z : Scheme.{0}) (f : Z ⟶ A) (z : Z) (k₂ : L₀.ι), f z ∈ W k₂ →
        gm f z (W k₂) (u k₂) = gw w₂ (f ≫ ι) z ((J ⟨⟩).1 ⟨⟩) k₂ * (gw w₁ (f ≫ ι) z (J ⟨⟩).2 k₂)⁻¹ := by
      intro Z f z k₂ hz
      show gm f z (W k₂) (res _ _ * (res _ _)⁻¹) = _
      rw [map_mul, map_inv, gm_res f z _ hz, gm_res f z _ hz]
      exact congrArg₂ (fun a b => a * b⁻¹) (gm_pull f ι z _ (show ι (f z) ∈ _ from l₂ k₂ hz) _)
        (gm_pull f ι z _ (show ι (f z) ∈ _ from l₁ k₂ hz) _)
    obtain ⟨s, hs⟩ := glue_unit Vo W l₀ (fun y hy => by
        obtain ⟨k₂, hk₂⟩ := exists_chart hL₀ (ι y)
        exact Opens.mem_iSup.2 ⟨k₂, hy, hk₂⟩) u (fun k₂ k₂' y hy => by
        rw [hu A (𝟙 A) y k₂ hy.1, hu A (𝟙 A) y k₂' hy.2]
        have hj : F₂ ((𝟙 A ≫ ι) y) ∈ L₂'.U ((J ⟨⟩).1 ⟨⟩) := by
          show F₂ (ι y) ∈ _; rw [pt₂]; exact ((memV y).1 hy.1.1).1
        have hk : F₁ ((𝟙 A ≫ ι) y) ∈ L₁.U (J ⟨⟩).2 := by
          show F₁ (ι y) ∈ _; rw [pt₁]; exact ((memV y).1 hy.1.1).2
        have a₂ := p₂ A (𝟙 A ≫ ι) y _ _ k₂ k₂' hj hj hy.1.2 hy.2.2
        have a₁ := p₁ A (𝟙 A ≫ ι) y _ _ k₂ k₂' hk hk hy.1.2 hy.2.2
        rw [gm_self hL₂ _ y hj, one_mul] at a₂
        rw [gm_self hL₁ _ y hk, one_mul] at a₁
        rw [a₁, a₂]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
    refine ⟨s, fun Z f z k₂ hz hk => ?_⟩
    have hw : f z ∈ W k₂ := ⟨hz, hk⟩
    rw [← hu Z f z k₂ hw, ← hs k₂, gm_res f z _ hw]
  choose s hs using glue
  exact ⟨⟨s⟩, fun Z f z j k k₂ hj hk hk₂ => hs _ Z f z k₂ ((mem_pull_iff (M := LB.div (L₂'.pull ψ) L₁) jA _ _).2
    ⟨(mem_pull_iff ψ _ _).2 hj, hk⟩) hk₂⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
