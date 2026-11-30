-- Prove2me | solution 1 for GlobalTheory.SecTwist.perf_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:57.51271+00:00
-- url     : https://prove2.me/submissions/ea45795b-c7f7-4a67-933b-052788602225

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_SecTwist_sec_ext_loc
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_SecTwist_gs_pullSec
import Theorems.hex_3e.hex_8f.Thm_GlobalTheory_SecTwist_perf_sec
import Theorems.hex_83.hex_f9.Thm_GlobalTheory_SecTwist_perf_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution {W : Scheme.{0}} (L : LB W) {K : Type} [Fintype K] (φ : K → (X ⟶ W)) (ε : K → ℤ)
    {f : X ⟶ Spec (CommRingCat.of R)} (Q : Perf f (LB.LinComb L φ ε)) (g : R →+* R') (hg : Function.Surjective g)
    {π : X' ⟶ X} {f' : X' ⟶ Spec (CommRingCat.of R')} (h : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
    {n : ℕ} (B : Matrix (Fin Q.a) (Fin n) R) (hB : Q.D₀ * B = 0)
    (hu : ∀ v : Fin Q.a → R', (Q.D₀.map g).mulVec v = 0 → ∃! z : Fin n → R', (B.map g).mulVec z = v)
    (sbar : LB.Sec (LB.LinComb L (fun k => π ≫ φ k) ε)) :
    ∃ s : LB.Sec (LB.LinComb L φ ε), IsPullSecLC L φ ε π s sbar := by
  obtain ⟨E, hE⟩ := perf_sec Q g h
  have h₀ : IsPullback (𝟙 X) f f (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨E₀, hE₀⟩ := perf_sec Q (RingHom.id R) h₀
  obtain ⟨v, hv⟩ := E.surjective (pullSec (chartPullOut L φ ε π _ fun _ => rfl) sbar)
  obtain ⟨z, hz, -⟩ := hu v.1 v.2
  choose z₀ hz₀ using fun l => hg (z l)
  have ker : (Q.D₀.map (RingHom.id R)).mulVec (B.mulVec z₀) = 0 := by
    rw [show Q.D₀.map (RingHom.id R) = Q.D₀ from rfl, Matrix.mulVec_mulVec, hB, Matrix.zero_mulVec]
  have hv₀ : ∀ k, g (B.mulVec z₀ k) = v.1 k := fun k => by
    rw [RingHom.map_mulVec, ← hz, show g ∘ z₀ = z from funext hz₀]
  refine ⟨pullSec (chartPullUnpull _ (𝟙 X) rfl) (E₀ ⟨_, ker⟩), fun j => ?_⟩
  have : sbar = pullSec (chartPullSame L _ φ ε π fun _ => rfl)
      (pullSec (chartPullUnpull _ (𝟙 X) rfl) (E₀ ⟨_, ker⟩)) := by
    refine sec_ext_loc fun y => ?_
    obtain ⟨i, hi⟩ := perf_cover Q (π y)
    have m₁ : π y ∈ (LB.LinComb L φ ε).U (Q.ch i) := Q.le i hi
    have m₂ : y ∈ (LB.LinComb L (fun k => π ≫ φ k) ε).U (Q.ch i) :=
      Set.mem_iInter.2 fun k => Set.mem_iInter.1 m₁ k
    refine ⟨Q.ch i, m₂, ?_⟩
    have a₁ := gs_pullSec (chartPullOut L φ ε π _ fun _ => rfl) sbar (𝟙 X') y (fun _ => Q.ch i) (mem_pull.2 m₁)
    rw [← hv, hE v i _ (𝟙 X') y hi, Category.id_comp, Category.id_comp, Category.id_comp] at a₁
    have a₂ := gs_pullSec (chartPullSame L _ φ ε π fun _ => rfl)
      (pullSec (chartPullUnpull _ (𝟙 X) rfl) (E₀ ⟨_, ker⟩)) (𝟙 X') y (Q.ch i) m₂
    rw [Category.id_comp] at a₂
    have a₃ := gs_pullSec (chartPullUnpull _ (𝟙 X) rfl) (E₀ ⟨_, ker⟩) π y (Q.ch i) m₁
    rw [Category.comp_id] at a₃
    have a₄ := hE₀ ⟨_, ker⟩ i _ π y hi
    refine a₁.symm.trans (Eq.trans ?_ (a₂.trans (a₃.trans a₄)).symm)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Category.comp_id, h.w, ← hv₀ k]
    exact congrArg (· * _) (cst_comp f' g y _).symm
  exact congrArg (fun s => s.f j) this
end GlobalTheory.SecTwist
