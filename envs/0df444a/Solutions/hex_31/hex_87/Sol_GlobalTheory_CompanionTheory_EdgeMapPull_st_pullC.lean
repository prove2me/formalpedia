-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EdgeMapPull.st_pullC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:29:41.843158+00:00
-- url     : https://prove2.me/submissions/bc53c49f-e29f-4e26-92d5-d92d9f2f5ae7

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_25.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCZsmul
import Theorems.hex_34.hex_aa.Thm_GlobalTheory_CompanionTheory_EdgeMapPull_d_pullC
import Theorems.hex_b0.hex_ba.Thm_GlobalTheory_CompanionTheory_EdgeMapPull_dvC_pullC
import Theorems.hex_77.hex_47.Thm_P2M_GlobalTheory_CompanionTheory_EdgeMapPull__C_pullC_fe5ca93f84c0
import Theorems.hex_77.hex_75.Thm_GlobalTheory_CompanionTheory_EdgeMapPull_pullC_zsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeMapPull
universe w w' w₁ w₁' u v u' v'
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'}
  {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w'} R} {F' : C' ⥤ ModuleCat.{w₁'} R'}
  {T : Res.{w} F} {T' : Res.{w₁} F'} {m : Mor F F' σ}
namespace GlobalTheory.CompanionTheory.EdgeMapPull
theorem _root_.solution (n : ResMor T T' m) {j : ℕ} (z : Cn F j) :
    ∀ (s k : ℕ) (x : Cn (T.K s) k), T.St z s k x → T'.St (m.pullC j z) s k (n.pullC s k x)
  | 0, k, x, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ιC_pullC n j z⟩
  | s + 1, k, x, h => by
    obtain ⟨a, rfl, ha⟩ := h
    refine ⟨n.pullC s k a, dvC_pullC n s k a, ?_⟩
    have := solution n z s (k + 1) _ ha
    rwa [pullC_zsmul, ← d_pullC] at this
end GlobalTheory.CompanionTheory.EdgeMapPull
