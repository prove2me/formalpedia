-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.cn_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:00:18.012654+00:00
-- url     : https://prove2.me/submissions/761a411a-11b9-4a19-a0ec-f873f99dd4f4

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Theorems.hex_0c.hex_74.Thm_GlobalTheory_CompanionTheory_TowFlat_cn_rel
import Theorems.hex_0a.hex_34.Thm_GlobalTheory_CompanionTheory_TowFlat_cn_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable {A B C : Cx.{1} W} {f : Cx.Hom A B (RingHom.id W)} {g : Cx.Hom B C (RingHom.id W)}
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution {A' B' C' : Cx.{1} W} {f' : Cx.Hom A' B' (RingHom.id W)} {g' : Cx.Hom B' C' (RingHom.id W)}
    (hS : Ses f g) (hS' : Ses f' g') (α : Cx.Hom A A' (RingHom.id W)) (μ : Cx.Hom B B' (RingHom.id W))
    (γ : Cx.Hom C C' (RingHom.id W)) (j : ℕ)
    (hf : ∀ x, f'.f (j + 1) (α.f (j + 1) x) = μ.f (j + 1) (f.f (j + 1) x))
    (hg : ∀ x, g'.f j (μ.f j x) = γ.f j (g.f j x)) (x : C.H j) :
    cn hS' j (γ.mapH j x) = α.mapH (j + 1) (cn hS j x) := by
  obtain ⟨z, β, w, rfl, hw, h1, h2⟩ := cn_rel hS j x
  rw [← hw]
  refine cn_eq hS' ⟨γ.mapZ j z, μ.f j β, α.mapZ (j + 1) w, rfl, rfl, ?_, ?_⟩
  · change g'.f j (μ.f j β) = γ.f j z.1
    rw [hg, h1]
  · change f'.f (j + 1) (α.f (j + 1) w.1) = _
    rw [hf, h2, μ.comm]
end GlobalTheory.CompanionTheory.TowFlat
