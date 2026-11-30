-- Prove2me | solution 1 for LateralTheory.E.LeafTw0LocGenPfA.res_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:40:15.984554+00:00
-- url     : https://prove2.me/submissions/fb4c3796-4a9d-4738-b50e-f841c3f6983f

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_b5.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_PowQEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPfA
namespace LateralTheory.E.LeafTw0LocGenPfA
theorem _root_.solution {q : ℕ} {B : Type} [CommRing B] [IsLocalRing B] (z : B)
    (hz : Polynomial.aeval z (Polynomial.cyclotomic q ℤ) = 0) :
    Polynomial.IsRoot (Polynomial.cyclotomic q (IsLocalRing.ResidueField B)) (IsLocalRing.residue B z) := by
  have h := Polynomial.aeval_algHom_apply (IsLocalRing.residue B).toIntAlgHom z (Polynomial.cyclotomic q ℤ)
  rw [hz, map_zero] at h
  rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot.def, Polynomial.eval_map]
  rw [Polynomial.aeval_def, algebraMap_int_eq] at h
  exact h
end LateralTheory.E.LeafTw0LocGenPfA
