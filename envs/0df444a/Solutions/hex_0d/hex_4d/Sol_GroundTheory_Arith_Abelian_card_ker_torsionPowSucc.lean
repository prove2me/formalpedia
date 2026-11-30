-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_ker_torsionPowSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:04:01.460131+00:00
-- url     : https://prove2.me/submissions/a2b6e7a4-09af-4232-9e2e-f3aac29c0574

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [IsAlgClosed F] [E.IsElliptic] hp [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (r : ℕ) :
    Nat.card (torsionPowSucc E p r).ker = Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) := by
  refine Nat.card_congr
    { toFun := fun Q => ⟨Q.1.1, (mem_torsionBy_natCast_iff E p _).mpr
        (congrArg Subtype.val ((AddMonoidHom.mem_ker).mp Q.2))⟩
      invFun := fun P => ⟨⟨P.1, ?_⟩, ?_⟩
      left_inv := fun Q => rfl
      right_inv := fun P => rfl }
  · rw [mem_torsionBy_natCast_iff, pow_succ, ← smul_smul,
      (mem_torsionBy_natCast_iff E p _).mp P.2, smul_zero]
  · rw [AddMonoidHom.mem_ker]
    exact Subtype.ext ((mem_torsionBy_natCast_iff E p _).mp P.2)
end GroundTheory.Arith.Abelian
