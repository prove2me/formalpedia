-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCris.map_adjoin_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:51:50.391554+00:00
-- url     : https://prove2.me/submissions/adbcb840-15c9-4f16-b2fb-8a6236aad990

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
import Theorems.hex_f2.hex_89.Thm_GlobalTheory_CompanionTheory_LatCris_map_dp_mem
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub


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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCris
variable {W A B C : Type} [CommRing W] [CommRing A] [Algebra W A] [CommRing B] [Algebra ℚ B]
  [CommRing C] [Algebra ℚ C]
namespace GlobalTheory.CompanionTheory.LatCris
theorem _root_.solution (T : A →+* B) (g : B →+* C) (f : W →+* C)
    (hf : ∀ w, g (T (algebraMap W A w)) = f w) (ξ : W) {l : ℕ} (hl : l ≠ 0) (M : ℕ) (d : ℕ → A)
    (hd : ∀ n, (n.factorial : A) * d n = algebraMap W A ξ ^ n) {s : A}
    (hs : s ∈ Algebra.adjoin W (Set.range d)) : g (T s) ∈ sub f ξ l M := by
  induction hs using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact map_dp_mem T g f hf ξ hl M n (hd n)
  | algebraMap x => rw [hf]; exact Subring.subset_closure (Or.inl (Set.mem_range_self x))
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
end GlobalTheory.CompanionTheory.LatCris
