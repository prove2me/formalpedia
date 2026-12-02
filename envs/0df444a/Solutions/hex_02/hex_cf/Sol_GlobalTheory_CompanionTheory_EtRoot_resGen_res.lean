-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtRoot.resGen_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:29:45.335681+00:00
-- url     : https://prove2.me/submissions/5fa4269d-80f9-48da-883d-d29a3ff4ee2d

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_13.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResGenRes
import Theorems.hex_05.hex_80.Thm_GlobalTheory_CompanionTheory_EtRoot_twGen_res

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtRoot
open CochainComplex CochainComplex.HomComplex
namespace GlobalTheory.CompanionTheory.EtRoot
theorem _root_.solution {q : ℕ} (i : ℤ) {V U : Scheme.{0}} (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (resGen i ζ) = resGen i (primRes g ζ) := by
  unfold resGen
  rw [← twGen_res i g ζ]
  unfold Sec.res Sec.map
  exact (NatTrans.naturality_apply (resι (ZMod q) (tw q i)).hom g.op (twGen i ζ)).symm
end GlobalTheory.CompanionTheory.EtRoot
