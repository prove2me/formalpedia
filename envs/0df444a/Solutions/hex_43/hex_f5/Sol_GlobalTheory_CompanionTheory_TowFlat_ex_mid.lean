-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.ex_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:37.117178+00:00
-- url     : https://prove2.me/submissions/77eb869a-9ee9-4f21-8d07-d7bc1a33f42f

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB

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
theorem _root_.solution (hS : Ses f g) (j : ℕ) (x : B.H j) (h : g.mapH j x = 0) : ∃ y, f.mapH j y = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hb : g.f j z.1 ∈ C.B j := mem_B_of_mk (g.mapZ j z) h
  obtain ⟨b, hbB, hbg⟩ := lift_B hS hb
  have h0 : g.f j (z.1 - b) = 0 := by rw [map_sub, hbg, sub_self]
  obtain ⟨a, ha⟩ := (hS.2.2 j _).1 h0
  have da : A.d j a = 0 := by
    apply hS.1 (j + 1)
    have hz : B.d j z.1 = 0 := z.2
    rw [map_zero, ← f.comm, ha, map_sub, d_of_B hbB, hz, sub_zero]
  refine ⟨Submodule.Quotient.mk ⟨a, da⟩, ?_⟩
  change Submodule.Quotient.mk (f.mapZ j ⟨a, da⟩) = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  change f.f j a - z.1 ∈ B.B j
  rw [ha, sub_sub_cancel_left]
  exact Submodule.neg_mem _ hbB
end GlobalTheory.CompanionTheory.TowFlat
