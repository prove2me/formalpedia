-- Prove2me | solution 1 for PositivityTheory.KB.zSeq_zk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:07:39.82584+00:00
-- url     : https://prove2.me/submissions/f539a78f-8ecb-4510-b014-8bbbb802e3d5

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_df.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_FinalOdd
import Mathlib
import Definitions.hex_56.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TorsionIntegers_Bridge
import Theorems.hex_65.hex_02.Thm_PositivityTheory_KB_lev_zk
import Theorems.hex_07.hex_f7.Thm_UpperTheory_V_KT_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.KL
namespace PositivityTheory.KB
private theorem step_heq (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) (m c : ℕ) {a b : ℕ} (e : a = b)
    (u : grpH (GL (Fin a) R) m) (v : grpH (GL (Fin b) R) m) (h : HEq u v) :
    HEq ((grpHMap (UpperTheory.V.ZK.psi R l a) m).hom u -
        c • (grpHMap (stab R a (l * a) (Nat.le_mul_of_pos_left _ hl)) m).hom u)
      ((grpHMap (psi R l b) m).hom v - c • (grpHMap (stab R b (l * b) (Nat.le_mul_of_pos_left _ hl)) m).hom v) := by
  subst e
  obtain rfl := eq_of_heq h
  rfl
end PositivityTheory.KB
end

set_option autoImplicit false
open UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) {n m : ℕ} (x : grpH (GL (Fin n) R) m) :
    ∀ t, HEq (UpperTheory.V.ZK.zSeq R hl x t) (zSeq R hl x t)
  | 0 => HEq.rfl
  | t + 1 => step_heq R hl m (l ^ (t + 2)) (lev_zk l n t) _ _ (solution R hl x t)
end PositivityTheory.KB
